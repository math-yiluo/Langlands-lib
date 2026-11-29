import Langlands.Global.AdelicIntrinsicParabolicExponentRestriction
import Langlands.Global.AdelicNormalizedLeviSliceAutomorphy
import Langlands.Global.AdelicStandardTopAutomorphy

/-! # Full-group weak terms of normalized weak Levi slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  (Q : StandardIndex F G fam.i fam.ν) {K : Subgroup (AdelicGroupPoints F G)}
  {d N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "M" => fam.M Q
local notation "j" => (fam.l Q ≫ fam.p Q)
local notation "A" => AdelicGroupPoints F G
local notation "B" => AdelicGroupPoints F M
local notation "low" => fam.intrinsicStandardFamily Q
local notation "KM" => K.comap (map F M G j).toMonoidHom
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
local notation "KinfM" => (KM).comap (ofInfinite F M).toMonoidHom
local notation "rhoM" => rho.restrict j
local notation "hsM" => fam.leviSmooth Q
local notation "hcM" => adelicDifferentialCommutator_of_smooth F M hsM
local notation "L" => fam.intrinsicStandardIndex Q Q le_rfl

local instance : IsAffineHom (fam.M Q).X.hom := (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local instance : IsAffine (fam.M Q).X.left := fam.affineM Q
local instance : LocallyOfFiniteType (fam.M Q).X.hom := fam.finiteTypeM Q

omit [NumberField F] in
/-- The outer index becomes the full-group index in its own intrinsic standard family. -/
theorem intrinsicStandardIndex_self : L = (low).top := by
  apply Subtype.ext
  exact (fam.intrinsicStandardRootData Q).2.2.1.symm

/-- A normalized weak Levi slice, including a central left translate, is its own full-group
weak constant term on the intrinsic Levi. -/
def NormalizedWeakLeviSliceTopStatement : Prop :=
  IsIwasawaCompact ((low).p (low).bot) KM → IsMaximalCompactSubgroup F M KM → IsClosedSubgroup rho →
  ∀ {Φ ψ : A → ℂ}, fam.IsWeakConstantTerm hsmooth Kinf rho Q Φ ψ →
    ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K) (b : B), (∀ m : B, Commute b m) →
      let g := fun m => fam.normalizedRelativeLeviSlice x k ψ (b * m)
      (low).IsWeakConstantTerm hsM KinfM rhoM (low).top g g

set_option maxHeartbeats 3200000 in
theorem normalizedWeakLeviSliceTop : fam.NormalizedWeakLeviSliceTopStatement Q rho hsmooth (K := K) := by
  classical
  intro hKM hMax hrho Φ ψ hψ x k b hb g
  obtain ⟨s, c, hC, hψ⟩ := hψ
  let I : StandardIndex F M (low).i (low).ν := (low).top
  have hI : L = I := fam.intrinsicStandardIndex_self Q
  let transport (J : StandardIndex F M (low).i (low).ν) (h : L = J) :
      ComplexCharacterParameter F (fam.P Q) ≃ₗ[ℂ] ComplexCharacterParameter F ((low).P J) :=
    h ▸ fam.intrinsicNestedParameterEquiv (le_rfl : Q ≤ Q)
  let E := transport I hI
  let u := s.filter (fun lam => parameterRealPart F (fam.P Q) lam = 0)
  let S := u.map E.toEquiv.toEmbedding
  let v (mu : ComplexCharacterParameter F ((low).P I)) (m : B) :=
    fam.normalizedRelativeLeviSlice x k (c (E.symm mu)) (b * m)
  have he (lam : ComplexCharacterParameter F (fam.P Q)) (m : B) :
      v (E lam) m = fam.normalizedRelativeLeviSlice x k (c lam) (b * m) := by
    dsimp only [v]
    rw [E.symm_apply_apply]
  have hSum : g = ∑ mu ∈ S, v mu := by
    funext m
    dsimp only [S]
    rw [Finset.sum_map, Finset.sum_apply]
    change fam.normalizedRelativeLeviSlice x k ψ (b * m) = ∑ lam ∈ u, v (E lam) m
    simp only [he, normalizedRelativeLeviSlice, hψ, unitaryExponentSum, Finset.sum_apply, Finset.mul_sum, u]
  have hReal (lam : ComplexCharacterParameter F (fam.P Q)) (hlam : lam ∈ u) :
      parameterRealPart F ((low).P I) (E lam) = 0 := by
    have hu := (fam.intrinsicNestedParameterEquiv_realPart_zero_iff (le_rfl : Q ≤ Q) lam).mpr
      (Finset.mem_filter.mp hlam).2
    have hReal' (J : StandardIndex F M (low).i (low).ν) (h : L = J) :
        parameterRealPart F ((low).P J) (transport J h lam) = 0 := by
      subst J
      exact hu
    exact hReal' I hI
  refine ⟨S, v, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [(low).constantTerm_top]
    exact hSum
  · intro mu hmu
    obtain ⟨lam, hlam, rfl⟩ := Finset.mem_map.mp hmu
    have hAut := fam.normalizedLeviSliceAutomorphy Q hsmooth rho hKM hMax hrho
      (c lam) (hC.automorphic lam (Finset.mem_filter.mp hlam).1) x k
    have hTrans := IsAutomorphicFunctionOn.leftTranslate hcM hAut b
    have hConj : (MulAut.conj b⁻¹).toMonoidHom = MonoidHom.id B := by
      apply MonoidHom.ext
      intro m
      change b⁻¹ * m * (b⁻¹)⁻¹ = m
      rw [(hb m).inv_left.eq, mul_assoc, inv_inv, inv_mul_cancel, mul_one]
    rw [hConj, Subgroup.map_id] at hTrans
    apply ((low).isAutomorphicOn_top_iff rhoM hsM hcM KinfM _).mpr
    change IsAutomorphicFunctionOn F M hsM hcM (rationalSubgroup F M) KinfM rhoM (v (E lam))
    rw [funext (he lam)]
    exact hTrans
  · intro mu hmu
    obtain ⟨lam, hlam, rfl⟩ := Finset.mem_map.mp hmu
    change (low).HasExponent I (E lam) (v (E lam))
    have hExp := fam.hasExponent_normalizedRelativeLeviSlice (le_rfl : Q ≤ Q) x k
      (hC.exponent lam (Finset.mem_filter.mp hlam).1)
    have hExp' : (low).HasExponent I (E lam) (fam.normalizedRelativeLeviSlice x k (c lam)) := by
      have hExp'' (J : StandardIndex F M (low).i (low).ν) (h : L = J) :
          (low).HasExponent J (transport J h lam) (fam.normalizedRelativeLeviSlice x k (c lam)) := by
        subst J
        exact hExp
      exact hExp'' I hI
    obtain ⟨n, hn⟩ := hExp'
    refine ⟨n, fun m => ?_⟩
    obtain ⟨p, hp, hval⟩ := hn (b * m)
    refine ⟨p, hp, fun a ha => ?_⟩
    specialize hval a ha
    let t := map F ((low).P I) M ((low).p I) a
    have hm : b * (t * m) = t * (b * m) := by
      rw [← mul_assoc, (hb t).eq, mul_assoc]
    unfold normalizedAction at hval ⊢
    rw [he, show b * (map F ((low).P I) M ((low).p I) a * m) =
      map F ((low).P I) M ((low).p I) a * (b * m) from hm]
    exact hval
  · unfold unitaryExponentSum
    rw [Finset.filter_eq_self.mpr (fun mu hmu => by
      obtain ⟨lam, hlam, rfl⟩ := Finset.mem_map.mp hmu
      exact hReal lam hlam)]
    exact hSum

end Langlands.Global.StandardParabolicFamily
