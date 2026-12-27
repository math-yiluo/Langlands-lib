import Langlands.Endoscopy.Weighted.RootPairCharacter
import Langlands.Endoscopy.Weighted.ScalarOrdinaryClasses
import Langlands.Endoscopy.Weighted.DistinguishedBase

/-! # Rational classes on the exceptional coroot line -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open RationalLie GeometricLie StableOrbit LocalDuality Representation
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

variable {D : BasedDatum} {Δ : Type*} [Group Δ] {M : Set D.I} {i : D.I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Finite Δ] {π : UnramifiedQuotient F Δ} {Z : ToralPoint D (SeparableClosure F)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {d : ℝ} {n : ℤ}
local notation "Ω" => SeparableClosure F

namespace LocalLieFamily.OrdinaryChart
variable {act : Δ →* D.datum.Aut} {C : LocalLevi π act M} {U : LocalLieFamily C e}
  {b : RegularParameter π act M} (A : U.OrdinaryChart b Z)

/-- Classes admitting a lift to an integral multiple of the specified coroot. -/
def corootClasses (i : D.I) : Set (U.family.data b).C :=
  {c | ∃ m, A.corootClass i m = A.index c}

theorem index_distinguished : A.index (U.distinguished b) = 0 := by
  have h : classInvariant Ω C.M (U.y b) A.j A.hj (U.orbit b).A (U.distinguished b) = 1 :=
    (U.orbit b).A.invariant_origin (GaloisPoint.conjugate_isLocallyConstant F Ω C.M)
      (centralizerEquiv Ω C.M (U.y b) A.j A.hj).toMonoidHom
      (centralizerEquiv_smul Ω C.M (U.y b) A.j A.hj)
  rw [index, ordinaryClass, h, _root_.map_one]
  rfl

theorem corootClass_eq_smul (i : D.I) (m : ℤ) : A.corootClass i m = m • A.corootClass i 1 := by
  simp only [corootClass, one_smul, map_zsmul]

variable (hr : ∀ r ∈ M, ∀ s ∈ M, D.datum.reflectionPerm r s ∈ M)
  (ha : ∀ g, (act g).indexEquiv '' M = M)

include hr ha in
theorem neg_coroot_of_nonsquare (ht : ToralPoint.OnePair F Z M i d)
    (r : ToralPoint.RootSquare F Z i n) (hn : ¬ IsSquare r.value) :
    ∃ τ : Gal(Ω/F), torusAction F Ω A.T τ (A.cocharacters (D.datum.coroot i)) =
      -A.cocharacters (D.datum.coroot i) := by
  rw [r.isSquare_iff, not_forall] at hn
  obtain ⟨τ, hτ⟩ := hn
  obtain ⟨⟨w, hw, he⟩, hv⟩ := A.chart (conjugateToralChart _ _ _ _ _) τ
  rw [he] at hv
  obtain ⟨θ, hc, hθ⟩ := ToralPoint.GaloisCorrection.lift (a := act (π.proj τ)) (Z := Z)
    (τ := τ) hw hv
  have hi : (act (π.proj τ)).indexEquiv i ∈ M :=
    (ha (π.proj τ)) ▸ Set.mem_image_of_mem _ ht.mem
  have hneg : θ.indexEquiv i = D.datum.reflectionPerm i i := by
    apply (hc.index_pair hr hi ht).resolve_left
    intro h
    have hx : θ.weightEquiv (D.datum.root i) = D.datum.root (θ.indexEquiv i) :=
      RootPairing.Hom.root_weightMap_apply _ _ _ _
    exact hτ (by rw [← hc.values, hx, h])
  have hh : θ.coweightEquiv (D.datum.coroot (θ.indexEquiv i)) = D.datum.coroot i := by
    change θ.coweightMap _ = _
    rw [RootPairing.Hom.coroot_coweightMap_apply, _root_.Equiv.symm_apply_apply]
  rw [hneg, D.datum.coroot_reflectionPerm, D.datum.coreflection_apply_self, map_neg] at hh
  refine ⟨τ⁻¹, ?_⟩
  rw [← map_neg A.cocharacters (D.datum.coroot i)]
  apply A.cocharacters.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply D.datum.flip.toPerfPair.injective
  refine LinearMap.ext fun x => ?_
  change D.datum.toLinearMap x
    (cocharacterAction (torusAction F Ω A.T) A.cocharacters τ⁻¹ (D.datum.coroot i)) =
    D.datum.toLinearMap x (-D.datum.coroot i)
  rw [A.dual_action, inv_inv, he, ← hθ, LinearEquiv.coe_coe]
  exact (θ.toLinearMap_weightEquiv x (D.datum.coroot i)).trans
    (congrArg (D.datum.toLinearMap x) (neg_eq_iff_eq_neg.mp hh))

include hr ha in
theorem two_smul_corootClass (ht : ToralPoint.OnePair F Z M i d)
    (r : ToralPoint.RootSquare F Z i n) (hn : ¬ IsSquare r.value) :
    (2 : ℤ) • A.corootClass i 1 = 0 := by
  obtain ⟨τ, hτ⟩ := A.neg_coroot_of_nonsquare hr ha ht r hn
  have h := Coinvariants.mk_self_apply (torusAction F Ω A.T) τ (A.cocharacters (D.datum.coroot i))
  rw [hτ, map_neg] at h
  rw [two_smul, corootClass, one_smul]
  exact neg_eq_iff_add_eq_zero.mp h

theorem corootClasses_eq_pair (hM : IsQuasiSplit C.M) (hi : i ∈ M)
    (ht : (2 : ℤ) • A.corootClass i 1 = 0) :
    ∃ c, A.corootClass i 1 = A.index c ∧ A.corootClasses i = {U.distinguished b, c} := by
  obtain ⟨hinj, hidx⟩ := A.ordinary_index hM
  have htor : A.corootClass i 1 ∈ Submodule.torsion ℤ _ := by
    exact (Submodule.mem_torsion_iff _).mpr
      ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by norm_num)⟩, ht⟩
  obtain ⟨c, hc⟩ := (hidx _).mpr ⟨htor, (1 : ℤ) • D.datum.coroot i,
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem _ hi)), rfl⟩
  refine ⟨c, hc.symm, ?_⟩
  ext a
  constructor
  · rintro ⟨m, hm⟩
    rw [A.corootClass_eq_smul] at hm
    obtain ⟨k, h | h⟩ := Int.even_or_odd' m
    · rw [h, mul_comm, mul_smul, ht, smul_zero] at hm
      exact Or.inl (hinj (hm.symm.trans A.index_distinguished.symm))
    · rw [h, add_smul, one_smul, mul_comm, mul_smul, ht, smul_zero, zero_add] at hm
      exact Or.inr (hinj (hm.symm.trans hc.symm))
  · rintro (rfl | h)
    · exact ⟨0, by rw [A.corootClass_eq_smul, zero_smul, A.index_distinguished]⟩
    · exact ⟨1, hc.symm.trans (congrArg A.index h.symm)⟩

end LocalLieFamily.OrdinaryChart

namespace RootInduction
variable {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut} {S : Set D.I}
  (E : RootInduction ρ σ S M) (f : Δ →* Γ) {C : LocalLevi π (σ.comp f) M}
  (U : LocalLieFamily C e) {b : RegularParameter π (ρ.comp f) S}
  (A : U.OrdinaryChart (E.localImage f b) Z)

theorem classes_of_nonsquare (hM : IsQuasiSplit C.M) (hz : toralOrbit S Z = b.val)
    (hi : i ∉ S) (ht : ToralPoint.OnePair F Z M i d) (r : ToralPoint.RootSquare F Z i n)
    (hn : ¬ IsSquare r.value) :
    ∃ c, A.corootClass i 1 = A.index c ∧ A.corootClasses i = {U.distinguished (E.localImage f b), c} ∧
      c ≠ U.distinguished (E.localImage f b) ∧ (E.local_character f U b).choose c = -1 := by
  have h := A.two_smul_corootClass (fun j hj k hk => (E.levi_reflects j hj k).mpr hk)
    (fun g => E.levi.2 (f g)) ht r hn
  obtain ⟨c, hc, he⟩ := A.corootClasses_eq_pair hM ht.mem h
  have hw := E.local_character_nonsquare f U A hz hi ht r hn hc
  rw [zpow_one] at hw
  refine ⟨c, hc, he, ?_, hw⟩
  intro h'
  rw [h', E.local_character_distinguished] at hw
  norm_num at hw

end RootInduction
end Langlands.Endoscopy.Weighted
