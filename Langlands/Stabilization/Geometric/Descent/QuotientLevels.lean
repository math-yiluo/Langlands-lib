import Langlands.Stabilization.Geometric.Descent.CentralUnits

/-! # Lifting the outside-level test through a central quotient -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints Filter

section Topological

variable {A B : Type*} [Group A] [Group B] [TopologicalSpace A] [IsTopologicalGroup A]

/-- A bounded element lies in a maximal compact subgroup if its image lies in the
image of that subgroup under a homomorphism with central kernel. -/
theorem mem_maximalCompact_of_map (p : A →* B) (hp : p.ker ≤ Subgroup.center A)
    {U K : Subgroup A} (hu : IsCompact (U : Set A)) {x : A} (hx : x ∈ U)
    (hk : IsCompact (K : Set A))
    (hm : ∀ L : Subgroup A, IsCompact (L : Set A) → K ≤ L → L = K)
    (he : p x ∈ K.map p) : x ∈ K := by
  obtain ⟨y, hy, hxy⟩ := he
  have hz : x * y⁻¹ ∈ Subgroup.center A := by
    apply hp
    rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, mul_inv_cancel]
  have hc : Commute x y⁻¹ := by
    have h := Subgroup.mem_center_iff.mp hz x
    rw [← mul_assoc, mul_assoc x y⁻¹ x] at h
    exact mul_left_cancel ((mul_assoc x x y⁻¹).symm.trans h)
  obtain ⟨V, hv, hzv⟩ := compact_subgroup_mul hc hu hk hx (K.inv_mem hy)
  exact (K.mul_mem_cancel_right (K.inv_mem hy)).mp (mem_maximalCompact_of_central hz hv hzv hk hm)

end Topological

namespace CentralQuotient

variable {F : Type u} [Field F] [NumberField F]
    {G Q : GroupScheme (Spec (CommRingCat.of F))}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G} {q : G ⟶ Q}
    (h : CentralQuotient i q)

include h in
theorem place_ker_central (v : Place F) :
    (G.affinePointsTarget q (placeCompletion F v)).ker ≤ Subgroup.center (PlaceGroupPoints F G v) := by
  intro x hx
  change x ≫ q.hom.hom = 1 at hx
  rw [← mem_range_kernelι_iff, h.quotient.2.2.2] at hx
  obtain ⟨z, rfl⟩ := hx
  exact Subgroup.mem_center_iff.mpr fun y => (commute_of_mem_center (h.central _ z) y).eq.symm

variable {S : Finset (Place F)} {K : Levels G} {s : rationalPoints G}
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (hK : HyperspecialOutside S K) (hs : BoundedOutside S s)

include h hS hK hs in
/-- Every adelic conjugator upstairs can be tested in the quotient for a bounded lift. -/
theorem conjugatesOutside_iff (g : AdelicGroupPoints F G) :
    ConjugatesOutside S K s g ↔ ConjugatesOutside S (quotientLevels q K)
      (rationalPoints.map q s) (AdelicGroupPoints.map F G Q q g) := by
  let := h.source.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  simp only [ConjugatesOutside, atPlace_map, localSection_map, ← map_inv, ← map_mul]
  refine forall_congr' fun v => forall_congr' fun hv => ⟨fun hy => Subgroup.mem_map_of_mem _ hy, ?_⟩
  intro hy
  obtain ⟨U, hu, hsu⟩ := hs v hv
  cases v with
  | inl w => exact (hv (hS w)).elim
  | inr v =>
    let t := atPlace F G (.inr v) g
    obtain ⟨hk, hm⟩ := (hK v hv).maximalCompact
    refine mem_maximalCompact_of_map _ (h.place_ker_central (.inr v))
      (U := U.map (MulAut.conj t).toMonoidHom) ?_ ⟨_, hsu, rfl⟩ hk hm hy
    exact hu.image (show Continuous (fun b => t * b * t⁻¹) by fun_prop)

/-- The finite-support choices upstairs for the outside intersection defining
levels in the descendant of a quotient point. -/
def levelLifts (q : G ⟶ Q) (S : Finset (Place F)) (K : Levels G) (x : rationalPoints Q) :
    Set (AdelicGroupPoints F G) :=
  {g | (∀ᶠ v in cofinite, atPlace F G v g = 1) ∧
    ConjugatesOutside S (quotientLevels q K) x (AdelicGroupPoints.map F G Q q g)}

include h hS hK hs in
theorem levelLifts_eq : levelLifts q S K (rationalPoints.map q s) =
    {g | (∀ᶠ v in cofinite, atPlace F G v g = 1) ∧ ConjugatesOutside S K s g} := by
  ext g
  exact and_congr_right fun _ => (h.conjugatesOutside_iff hS hK hs g).symm

include h in
theorem levelLifts_nonempty {x : rationalPoints Q}
    (hint : ∀ᶠ v in cofinite, localSection x v ∈ quotientLevels q K v)
    (hx : invariantWeight h.target S (quotientLevels q K) x ≠ 0) :
    (levelLifts q S K x).Nonempty := by
  obtain ⟨a, ha⟩ := ((invariantWeight_ne_zero_iff _ _ _ _).mp hx).2
  exact h.exists_conjugator S _ _ hint a ha

include h hS hK hs in
theorem exists_conjugatesOutside_iff
    (hint : ∀ᶠ v in cofinite, localSection (rationalPoints.map q s) v ∈ quotientLevels q K v) :
    (∃ g, ConjugatesOutside S K s g) ↔
      ∃ a, ConjugatesOutside S (quotientLevels q K) (rationalPoints.map q s) a := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨_, (h.conjugatesOutside_iff hS hK hs g).mp hg⟩
  · rintro ⟨a, ha⟩
    obtain ⟨g, _, hg⟩ := h.exists_conjugator S _ _ hint a ha
    exact ⟨g, (h.conjugatesOutside_iff hS hK hs g).mpr hg⟩

include hS hK hs in
theorem invariantWeight_eq
    (hint : ∀ᶠ v in cofinite, localSection (rationalPoints.map q s) v ∈ quotientLevels q K v)
    (he : IsElliptic h.source s ↔ IsElliptic h.target (rationalPoints.map q s)) :
    invariantWeight h.source S K s =
      invariantWeight h.target S (quotientLevels q K) (rationalPoints.map q s) := by
  simp only [invariantWeight, he, h.exists_conjugatesOutside_iff hS hK hs hint]

end CentralQuotient
end Langlands.Stabilization.Geometric.Descent
