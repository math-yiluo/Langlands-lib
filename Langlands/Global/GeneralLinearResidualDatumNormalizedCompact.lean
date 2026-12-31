import Langlands.Global.GeneralLinearResidualDatumCompactReduction
import Langlands.Global.GeneralLinearResidualDatumLeviCoordinates

/-! # The normalized Levi coordinates of a permutation integral and its input -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 550000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily StandardParabolicFamily
open AdelicBlockEisensteinGeometry
open Langlands.Automorphic.GroupSchemeFunctions

open Langlands.GeneralLinear (BlockShape)
variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
local notation "fam" => family F n
local notation "J" => blockIndex F n B
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
local notation "Ad" => AdelicGroupPoints F G
local notation "K₀" => standardCompactPoints F n
local notation "M₀" => AdelicGroupPoints F (StandardParabolicFamily.M (fam) J)
local notation "U₀" => parabolicUnipotentImage F (StandardParabolicFamily.p (fam) J) (StandardParabolicFamily.iU (fam) J)
local notation "ι" => AdelicGroupPoints.map F (StandardParabolicFamily.M (fam) J) G (StandardParabolicFamily.l (fam) J ≫ StandardParabolicFamily.p (fam) J)
open AdelicBlockDeterminantCharacter AdelicBlockParabolic AdelicBlockScalarSections
open Langlands.Automorphic PrimitiveAdelicHeight

variable (w : Equiv.Perm (Fin B.length))
local notation "T" => B.permute w.symm
local notation "I'" => blockIndex F n T

/-- Equality of the actual matrix entries after reordering the Levi factors.
The two copies of a block may have propositionally equal sizes. -/
def IsReorderedLevi (X Y : FullLevi F B) : Prop :=
  ∀ i, HEq (X (w.symm i)) (Y i)

private theorem slice_transport {D : BlockShape n} (he : D = B) (φ : AdelicGL F n → ℂ)
    (l : standardCompact F n) (Z : FullLevi F D) :
    ∃ Y : FullLevi F B, (∀ (i : Fin D.length) (j : Fin B.length), i.val = j.val → HEq (Z i) (Y j)) ∧
      normalizedSlice F D φ l Z = normalizedSlice F B φ l Y := by
  subst D
  refine ⟨Z, fun i j h => ?_, rfl⟩
  rw [Fin.ext h]

private theorem normalized_output {v : Ad → ℂ} (hv : v ∈ datumAutomorphicSpace F B)
    (u : AdelicGroupPoints F ((fam).U I')) (x : AdelicGroupPoints F ((fam).M I'))
    (k : K₀) (s : Fin B.length → ℂ) :
    let c := parameterPower F ((fam).P I') (-halfModulusParameter F ((fam).P I'))
      (AdelicGroupPoints.map F ((fam).M I') ((fam).P I') ((fam).l I') x)
    let m := AdelicGroupPoints.map F ((fam).M I') ((fam).M J) (datumBlockConjugation F B w) x
    c * datumPermutationOperator F B w v s
        (AdelicGroupPoints.map F ((fam).U I') G ((fam).iU I' ≫ (fam).p I') u *
          (AdelicGroupPoints.map F ((fam).M I') G ((fam).l I' ≫ (fam).p I') x * k.val)) =
      (leviHalfCharacter F B (leviPointsHom B m) : ℂ)⁻¹ *
        datumPermutationOperator F B w (datumLeviTranslate F B m v) s k.val := by
  intro c m
  let e := datumBlockConjugation F B w
  let hK := isIwasawaCompact_p F n J
  let hK' := isIwasawaCompact_p F n I'
  let lam := datumBlockParameter F B s
  have hU := (fam).isUnipotentRadical J
  have hV := (fam).isUnipotentRadical I'
  have hw := datumBlockConjugation_spec F B w
  have hinv := hK.intertwiningOperator_leftInvariant ((fam).iU J) ((fam).iU I')
    (datumBlockRetraction F T) hK' hU hV hv.1 lam hw ((fam).isCompatible J).levi
  have hrad : IsLeftInvariantUnder F G U₀ v := fun y hy => hv.1 y (Subgroup.mem_sup_left hy)
  let : Smooth ((fam).U I').X.hom := hV.1.smooth
  let : LocallyOfFiniteType ((fam).U I').X.hom := inferInstance
  have hmul := hK.intertwiningOperator_levi_mul hK' intertwiningStabilizerModulus
    (fam).connectedReductive ((fam).isCompatible J).parabolic hU ((fam).isCompatible J).levi
    ((fam).isCompatible I').parabolic hV ((fam).isCompatible I').levi hw
    (datumBlockRetraction_spec F T) hv.2.1.1 hrad lam x k.val
  have hι : ι m = AdelicGroupPoints.map F ((fam).P J) G ((fam).p J)
      (AdelicGroupPoints.map F ((fam).M I') ((fam).P J) (e ≫ (fam).l J) x) := by
    rw [map_comp_apply_of_hom, map_comp_apply_of_hom]
  refine (congrArg (c * ·) (hinv _ (Subgroup.mem_sup_left (show _ ∈ parabolicUnipotentImage F
    ((fam).p I') ((fam).iU I') from ⟨u, rfl⟩)) _)).trans ?_
  rw [mul_assoc] at hmul
  rw [map_comp_apply_of_hom]
  rw [← datumHalfModulus F B m, ← parameterPower_neg]
  unfold datumLeviTranslate
  rw [hι]
  have hm : AdelicGroupPoints.map F ((fam).M J) ((fam).P J) ((fam).l J) m =
      AdelicGroupPoints.map F ((fam).M I') ((fam).P J) (e ≫ (fam).l J) x := by
    rw [map_comp_apply_of_hom]
  rw [hm]
  exact hmul

private theorem normalized_input {φ : AdelicGL F n → ℂ}
    (hrad : IsLeftInvariantUnder F G U₀ (φ ∘ adelicHomeomorph F n))
    (u : AdelicGroupPoints F ((fam).U J)) (x : AdelicGroupPoints F ((fam).M J))
    (k : K₀) :
    let c := parameterPower F ((fam).P J) (-halfModulusParameter F ((fam).P J))
      (AdelicGroupPoints.map F ((fam).M J) ((fam).P J) ((fam).l J) x)
    c * (φ ∘ adelicHomeomorph F n)
        (AdelicGroupPoints.map F ((fam).U J) G ((fam).iU J ≫ (fam).p J) u * (ι x * k.val)) =
      normalizedSlice F B φ ⟨adelicEquiv F n k.val, k.property⟩ (leviPointsHom B x) := by
  intro c
  refine (congrArg (c * ·) (hrad _ (show _ ∈ U₀ from ⟨u, rfl⟩) _)).trans ?_
  change c * φ (adelicEquiv F n (ι x * k.val)) = _
  dsimp only [c, normalizedSlice]
  rw [parameterPower_neg, datumHalfModulus, leviEmbedding_leviPointsHom, map_mul]
  rfl

/-- Both values are multiplied by the same nonzero scalar. The section is
read at the target Levi tuple, while the integral uses the source tuple. -/
theorem exists_normalizedCompact (he : T = B) {φ : AdelicGL F n → ℂ}
    (hv : φ ∘ adelicHomeomorph F n ∈ datumAutomorphicSpace F B) (p : Ad) :
    ∃ (m : M₀) (Y : FullLevi F B) (k : K₀) (c : ℂ), c ≠ 0 ∧
      IsReorderedLevi F B w (leviPointsHom B m) Y ∧
      c * (φ ∘ adelicHomeomorph F n) p =
        normalizedSlice F B φ ⟨adelicEquiv F n k.val, k.property⟩ Y ∧
      ∀ s : Fin B.length → ℂ,
        c * datumPermutationOperator F B w (φ ∘ adelicHomeomorph F n) s p =
          (leviHalfCharacter F B (leviPointsHom B m) : ℂ)⁻¹ *
          datumPermutationOperator F B w (datumLeviTranslate F B m (φ ∘ adelicHomeomorph F n)) s k.val := by
  let v := φ ∘ adelicHomeomorph F n
  let hK' := isIwasawaCompact_p F n I'
  obtain ⟨u, x, k, hp⟩ := ParabolicSliceAutomorphy.exists_radical_levi_compact (fam) I' hK' p
  let e := datumBlockConjugation F B w
  let m := AdelicGroupPoints.map F ((fam).M I') ((fam).M J) e x
  let l : standardCompact F n := ⟨adelicEquiv F n k.val, k.property⟩
  let c := parameterPower F ((fam).P I') (-halfModulusParameter F ((fam).P I'))
    (AdelicGroupPoints.map F ((fam).M I') ((fam).P I') ((fam).l I') x)
  obtain ⟨Y,hY,hsl⟩ := slice_transport F B he φ l (leviPointsHom T x)
  refine ⟨m, Y, k, c, parameterPower_ne_zero _ _, ?_, ?_, fun s => ?_⟩
  · intro i
    exact HEq.trans (heq_of_eq (leviPointsHom_datumBlockConjugation F B w x i)) (hY i i rfl)
  · have hrad : IsLeftInvariantUnder F G
        (parabolicUnipotentImage F ((fam).p I') ((fam).iU I')) v := by
      rw [he]
      exact fun y hy => hv.1 y (Subgroup.mem_sup_left hy)
    rw [hp, ← hsl]
    exact normalized_input F T hrad u x k
  rw [hp]
  exact normalized_output F B w hv u x k s

end Langlands.Global.GeneralLinearResidual
