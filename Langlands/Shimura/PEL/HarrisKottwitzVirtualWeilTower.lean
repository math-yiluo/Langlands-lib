import Langlands.Shimura.PEL.HarrisKottwitzVirtualRealization
import Langlands.AlgebraicGeometry.Picard.RelativeDualKernelCharacterBijectiveProof
import Langlands.AlgebraicGeometry.Picard.FiniteWeilTransitionProof

/-! # Intrinsic Weil comparison for the abelian p-divisible tower -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.GroupScheme Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (P : Prerequisites.{0}) {B : AbelianScheme (Spec (CommRingCat.of k))}
    (Y : DualWitness B)

local notation "R" => CommRingCat.of k
local notation "G" => B.pDivisibleGroup p
local notation "Gd" => (Y.dual P).pDivisibleGroup p
local notation "L" n:max => (G).inclusions.obj n
local notation "Ld" n:max => (Gd).inclusions.obj n
local notation "chi" n:max => dualTorsionCharacter P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability Y.hasDual Y.inverseBundle Y.evaluation (p ^ n)
local notation "ki" n:max => relativeDualMultiplicationKernelIso P.preservation P.composition
  P.unitCoherence P.associativity P.comparison P.symmetry P.stability Y.hasDual
  Y.inverseBundle Y.evaluation ((p ^ n : ℕ) : ℤ)

local instance (G₁ : PDivisibleGroup (CommRingCat.of k) p) (m : ℕ) :
    IsFinite (G₁.inclusions.obj m).X.hom := (G₁.finiteLocallyFree m).1
local instance (G₁ : PDivisibleGroup (CommRingCat.of k) p) (m : ℕ) :
    Flat (G₁.inclusions.obj m).X.hom := (G₁.finiteLocallyFree m).2.1
local instance (G₁ : PDivisibleGroup (CommRingCat.of k) p) (m : ℕ) :
    LocallyOfFinitePresentation (G₁.inclusions.obj m).X.hom := (G₁.finiteLocallyFree m).2.2

private theorem weil_bijective (n : ℕ) (T : Over (Spec R)) :
    Function.Bijective (fun y : T ⟶ (Ld n).X => (chi n) y) := by
  have hm : AbelianScheme.IsIsogeny (AbelianScheme.multiplication B ((p ^ n : ℕ) : ℤ)) :=
    GroupScheme.multiplicationIsogeny _ B.toGrp inferInstance inferInstance inferInstance _
      (by exact_mod_cast pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  have h := relativeDualKernelCharacterBijective P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability _ B B Y.hasDual Y.hasDual
    Y.inverseBundle Y.evaluation Y.inverseBundle Y.evaluation _ hm T
  constructor
  · intro y z hyz
    have hc := congrArg (fun t => t ≫ (ki n).hom.hom.hom) (h.injective hyz)
    simpa only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id] using hc
  · intro χ
    obtain ⟨z, hz⟩ := h.surjective χ
    refine ⟨z ≫ (ki n).hom.hom.hom, ?_⟩
    change (chi n) (z ≫ (ki n).hom.hom.hom) = χ
    unfold dualTorsionCharacter
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
    exact hz

private def weilPoints (n : ℕ) (T : Over (Spec R)) :
    (T ⟶ (Ld n).X) ≃* (T ⟶ (schemeDual (L n)).X) := by
  let e : Additive (T ⟶ (Ld n).X) ≃+ (characters (L n)).obj (op T) :=
    AddEquiv.ofBijective (dualTorsionCharacterAddHom P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability Y.hasDual Y.inverseBundle Y.evaluation
      (p ^ n) T) (weil_bijective (p := p) P Y n T)
  let d := ((schemeDualCharacters (L n)).app (op T)).addCommGroupIsoToAddEquiv
  exact (e.trans d.symm).toMultiplicative

private theorem weilPoints_character (n : ℕ) (T : Over (Spec R)) (y : T ⟶ (Ld n).X) :
    (schemeDualCharacters (L n)).hom.app (op T)
      (Additive.ofMul (weilPoints (p := p) P Y n T y)) = (chi n) y := by
  let d := ((schemeDualCharacters (L n)).app (op T)).addCommGroupIsoToAddEquiv
  exact d.apply_symm_apply _

private theorem weilPoints_restrict (n : ℕ) {T U : Over (Spec R)} (a : U ⟶ T) (y : T ⟶ (Ld n).X) :
    weilPoints (p := p) P Y n U (a ≫ y) = a ≫ weilPoints (p := p) P Y n T y := by
  apply Additive.ofMul.injective
  apply ((schemeDualCharacters (L n)).app (op U)).addCommGroupIsoToAddEquiv.injective
  change (schemeDualCharacters (L n)).hom.app (op U) (Additive.ofMul _) =
    (schemeDualCharacters (L n)).hom.app (op U) (Additive.ofMul (a ≫ _))
  rw [weilPoints_character, ← schemeDualCharacters_restrict, weilPoints_character]
  exact (dualTorsionCharacter_restrict P.preservation P.composition P.unitCoherence P.associativity
    P.comparison P.symmetry P.stability Y.hasDual Y.inverseBundle Y.evaluation (p ^ n) a y)

/-- The isomorphism of finite levels with the dual of the original torsion scheme. -/
def weilLevelIso (n : ℕ) : Ld n ≅ schemeDual (L n) :=
  CommGroupScheme.isoOfGroupIso (GroupScheme.isoOfPoints (weilPoints (p := p) P Y n)
    (fun a y => weilPoints_restrict (p := p) P Y n a y))

theorem weilLevelIso_character (n : ℕ) (T : Over (Spec R)) (y : T ⟶ (Ld n).X) :
    (schemeDualCharacters (L n)).hom.app (op T)
      (Additive.ofMul (y ≫ (weilLevelIso (p := p) P Y n).hom.toMul.hom.hom)) = (chi n) y := by
  have he : y ≫ (weilLevelIso (p := p) P Y n).hom.toMul.hom.hom =
      weilPoints (p := p) P Y n T y :=
    GroupScheme.comp_isoOfPoints_hom (weilPoints (p := p) P Y n)
      (fun a z => weilPoints_restrict (p := p) P Y n a z) T y
  rw [he, weilPoints_character]

open private transfer_ι inclusion_ι from Langlands.AbelianScheme.PDivisibleGroup

private theorem weil_transfer {m n : ℕ} (i : m ⟶ n) (T : Over (Spec R))
    (x : T ⟶ (L n).X) (y : T ⟶ (Ld m).X) :
    characterEvaluation ((chi m) y) (x ≫ ((G).transfer i).toMul.hom.hom) =
      characterEvaluation ((chi n) (y ≫ ((Gd).inclusions.map i).toMul.hom.hom)) x := by
  have hι (a : ℕ) := congrArg (fun φ => φ.hom.hom)
    (relativeDualMultiplicationKernelIso_inv_ι P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability Y.hasDual Y.inverseBundle Y.evaluation
      ((p ^ a : ℕ) : ℤ))
  simp only [Grp.comp_hom_hom] at hι
  have hmn : AbelianScheme.multiplication B ((p ^ (n - m) : ℕ) : ℤ) ≫
      AbelianScheme.multiplication B ((p ^ m : ℕ) : ℤ) = AbelianScheme.multiplication B ((p ^ n : ℕ) : ℤ) := by
    unfold AbelianScheme.multiplication
    rw [Preadditive.zsmul_comp, Category.id_comp, smul_smul, ← Nat.cast_mul, ← pow_add,
      Nat.sub_add_cancel (leOfHom i)]
  unfold dualTorsionCharacter dualKernelPointCharacter
  refine dualKernelCharacter_evaluation_comp _ _ _ hmn Y.hasDual Y.hasDual Y.hasDual
    P.stability _ _ ?_ _ _ _ ?_ x
  · simp only [Category.assoc]
    rw [hι, hι]
    exact congrArg (fun t => y ≫ t) (congrArg (fun φ => φ.hom.hom)
      (inclusion_ι (Y.dual P) p i)).symm
  · exact congrArg (fun φ => φ.hom.hom) (transfer_ι B p i)

private theorem weilLevelIso_natural {m n : ℕ} (i : m ⟶ n) :
    (Gd).inclusions.map i ≫ (weilLevelIso (p := p) P Y n).hom =
      (weilLevelIso (p := p) P Y m).hom ≫ schemeDualMap ((G).transfer i) := by
  apply Additive.toMul.injective
  apply Grp.hom_ext
  let T := (Ld m).X
  let f := (weilLevelIso (p := p) P Y n).hom
  let g := (weilLevelIso (p := p) P Y m).hom
  apply Additive.ofMul.injective
  apply ((schemeDualCharacters (L n)).app (op T)).addCommGroupIsoToAddEquiv.injective
  change (schemeDualCharacters (L n)).hom.app (op T) (Additive.ofMul
      (((Gd).inclusions.map i).toMul.hom.hom ≫ f.toMul.hom.hom)) =
    (schemeDualCharacters (L n)).hom.app (op T) (Additive.ofMul
      (g.toMul.hom.hom ≫ (schemeDualMap ((G).transfer i)).toMul.hom.hom))
  refine Eq.trans ?_ (schemeDualCharacters_precompose ((G).transfer i) T g.toMul.hom.hom).symm
  apply FiniteDual.relativeHom_ext
  intro U a x
  rw [← Category.id_comp a, ← relativeHomLocalPoints_restrict, ← relativeHomLocalPoints_restrict,
    relativeHomLocalPoints_id, relativeHomLocalPoints_id, restrict_precompose,
    schemeDualCharacters_restrict, schemeDualCharacters_restrict]
  dsimp only [f, g]
  rw [← Category.assoc, weilLevelIso_character, weilLevelIso_character]
  exact (weil_transfer (p := p) P Y i U x a).symm.trans
    (evaluation_precompose ((G).transfer i) ((chi m) a) x).symm

/-- The intrinsic Weil comparison of the dual abelian tower with the Cartier dual. -/
def weilTowerIso (Δ : VirtualDieudonne p k) : Gd ≅ (G).dual Δ.exactness := by
  let e : (Gd).inclusions ≅ ((G).dual Δ.exactness).inclusions :=
    NatIso.ofComponents (fun n => weilLevelIso (p := p) P Y n)
      (fun i => weilLevelIso_natural (p := p) P Y i)
  exact { hom := PDivisibleGroup.Hom.ofNaturalTransformation e.hom
          inv := PDivisibleGroup.Hom.ofNaturalTransformation e.inv
          hom_inv_id := Subtype.ext e.hom_inv_id
          inv_hom_id := Subtype.ext e.inv_hom_id }

theorem isWeilDual_weilTowerIso (Δ : VirtualDieudonne p k) :
    IsWeilDual (P := P) B Y Δ (weilTowerIso P Y Δ) :=
  fun n T y => weilLevelIso_character (p := p) P Y n T y
end Langlands.Shimura.PEL.KottwitzPointCount.VirtualDatum
