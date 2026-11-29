import Langlands.GroupScheme.Rational.SemistandardParabolicDoubleCosetStatement
import Langlands.GroupScheme.Rational.SemistandardSpectralDynamicCoverageProof
import Langlands.GroupScheme.Rational.RelativeRootSystemProof
import Langlands.GroupScheme.Rational.DominantChamberMove
import Langlands.GroupScheme.Rational.CocharacterStandardFace
import Langlands.GroupScheme.Rational.StandardParabolicPointsProof
import Langlands.GroupScheme.Rational.GenericCocharacter

/-! # The double-coset bijection for semistandard parabolics -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- Translating a representative by `a` on the left and `b⁻¹` on the right
transports double cosets when the subgroups are conjugated by `a` and `b`. -/
private def translateDoubleCosets {X : Type*} [Group X] {H K H' K' : Subgroup X}
    (a b : X) (hH : H = H'.comap (MulAut.conj a).toMonoidHom)
    (hK : K = K'.comap (MulAut.conj b).toMonoidHom) :
    DoubleCoset.Quotient (↑H : Set X) ↑K ≃ DoubleCoset.Quotient (↑H' : Set X) ↑K' :=
  Quotient.congr ((Equiv.mulLeft a).trans (Equiv.mulRight b⁻¹)) (by
    intro x y
    change DoubleCoset.setoid ↑H ↑K x y ↔ DoubleCoset.setoid ↑H' ↑K' (a * x * b⁻¹) (a * y * b⁻¹)
    rw [hH, hK]
    simp only [DoubleCoset.rel_iff, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨h, hh, k, hk, rfl⟩
      exact ⟨a * h * a⁻¹, hh, b * k * b⁻¹, hk, by group⟩
    · rintro ⟨h, hh, k, hk, he⟩
      refine ⟨a⁻¹ * h * a, by simpa [mul_assoc] using hh,
        b⁻¹ * k * b, by simpa [mul_assoc] using hk, ?_⟩
      calc
        y = a⁻¹ * (a * y * b⁻¹) * b := by group
        _ = a⁻¹ * (h * (a * x * b⁻¹) * k) * b := by rw [he]
        _ = a⁻¹ * h * a * x * (b⁻¹ * k * b) := by group)

section Standardization

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G}

/-- The same normalizer point brings a semistandard parabolic to a standard
parabolic and its distinguished Levi to the corresponding standard Levi. -/
private theorem exists_standard_parabolic_and_weyl_subgroup
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    {ν : cocharacterLattice T} (hν : IsGenericCocharacter i ν)
    (p : SemistandardSpectralIndex i) :
    ∃ (a : normalizerPoints i) (J : Set (characterLattice T)), J ⊆ simpleRelativeRoots i ν ∧
      p.parabolic.rationalPoints =
        (standardParabolicPoints i ν J).comap (MulAut.conj (a : rationalPoints G)).toMonoidHom ∧
      semistandardLeviRelativeWeylSubgroup i p.toLevi =
        (standardRelativeWeylGroup i ν J).comap
          (MulAut.conj (QuotientGroup.mk a : relativeWeylGroup i)).toMonoidHom := by
  have := hi.isSplitSubtorus.mono
  obtain ⟨ξ, hξ⟩ := semistandardSpectralDynamicCoverage k G hG T i hi p
  obtain ⟨a, ha⟩ := (relativeRootSystem k G hG T i hi).exists_normalizerPoint_dominant
    i hi.isSplitSubtorus.1 ν ξ
  let ζ := cocharacterAut (normalizingAut i a) ξ
  let J := simpleRootFace i ν ζ
  have hζ : IsStandardCocharacter i ν J ζ :=
    isStandardCocharacter_simpleRootFace i ν fun α hα =>
      ha α (simpleRelativeRoots_subset_positive i ν hα)
  obtain ⟨hP, hM, _⟩ := (standardCocharacter k G hG T i hi ν hν J hζ.1).2 ζ hζ
  have hconj :
      (CommGroupScheme.groupHom ξ ≫ i) ≫ (G.innerIso (a : rationalPoints G)).hom =
        CommGroupScheme.groupHom ζ ≫ i :=
    (groupHom_cocharacterAut_comp i a ξ).symm
  have hp : p.parabolic = (standardParabolic i ν J).comap
      (G.innerIso (a : rationalPoints G)).hom := by
    rw [← hξ]
    change Dynamic.parabolic (CommGroupScheme.groupHom ξ ≫ i) = _
    rw [Dynamic.parabolic_eq_comap_of_iso _ (G.innerIso (a : rationalPoints G)), hconj, ← hP]
  have hm : p.levi = (standardLevi i ν J).comap (G.innerIso (a : rationalPoints G)).hom := by
    rw [← hξ]
    change Dynamic.centralizer (CommGroupScheme.groupHom ξ ≫ i) = _
    rw [Dynamic.centralizer_eq_comap_of_iso _ (G.innerIso (a : rationalPoints G)), hconj, ← hM]
  have hz : torusCentralizer i ≤ p.levi := by
    rw [← hξ]
    exact torusCentralizer_le_dynamicCentralizer i (CommGroupScheme.groupHom ξ)
  refine ⟨a, J, hζ.1, ?_, ?_⟩
  · rw [hp, SubgroupFunctor.rationalPoints_comap_innerIso_hom]
  · ext w
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
    rw [mk_mem_semistandardLeviRelativeWeylSubgroup_iff i p.toLevi hz n, Subgroup.mem_comap]
    let π := QuotientGroup.mk' ((centralizerPoints i).subgroupOf (normalizerPoints i))
    change (n : rationalPoints G) ∈ p.levi.rationalPoints ↔
      π a * π n * (π a)⁻¹ ∈ standardRelativeWeylGroup i ν J
    have hπ : π a * π n * (π a)⁻¹ = π (a * n * a⁻¹) := by simp only [map_mul, map_inv]
    rw [hm, SubgroupFunctor.mem_rationalPoints_comap_innerIso_hom, hπ]
    exact (hi.isSplitSubtorus.mem_standardParabolicPoints_iff ν J (a * n * a⁻¹)).2

end Standardization

/-- The rational double-coset comparison sends the Weyl class of a normalizer
point to the parabolic double coset of that point, for any semistandard pair. -/
theorem semistandardParabolicDoubleCoset : SemistandardParabolicDoubleCosetStatement.{u} := by
  intro k _ G hG T i hi p q
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨ν, hν⟩ := hi.isSplitSubtorus.1.exists_genericCocharacter i
  obtain ⟨a, J, hJ, hp, hWp⟩ := exists_standard_parabolic_and_weyl_subgroup hG hi hν p
  obtain ⟨b, K, hK, hq, hWq⟩ := exists_standard_parabolic_and_weyl_subgroup hG hi hν q
  obtain ⟨e, he⟩ := (standardParabolicPointsStatement_proof k G hG T i hi ν hν).2.2.2 J K hJ hK
  let π := QuotientGroup.mk' ((centralizerPoints i).subgroupOf (normalizerPoints i))
  let eW := translateDoubleCosets (π a) (π b) hWp hWq
  let eG := translateDoubleCosets (a : rationalPoints G) (b : rationalPoints G) hp hq
  refine ⟨eW.trans (e.trans eG.symm), fun n => eG.injective ?_⟩
  change eG (eG.symm (e (eW (DoubleCoset.mk _ _ (π n))))) =
    eG (DoubleCoset.mk _ _ (n : rationalPoints G))
  rw [Equiv.apply_symm_apply]
  have hπ : π a * π n * (π b)⁻¹ = π (a * n * b⁻¹) := by simp only [map_mul, map_inv]
  change e (DoubleCoset.mk _ _ (π a * π n * (π b)⁻¹)) =
    DoubleCoset.mk _ _ ((a : rationalPoints G) * (n : rationalPoints G) * (b : rationalPoints G)⁻¹)
  rw [hπ]
  exact he (a * n * b⁻¹)

end Langlands.GroupScheme
