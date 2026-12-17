import Langlands.AlgebraicGeometry.NormalizationDefect.Fibres
import Langlands.AlgebraicGeometry.Modules.FiniteSupportSectionsDecomposition
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Decomposition of the normalization quotient under a free deck action -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.AlgebraicGeometry.Defect
open Modules Modules.DerivedSections

variable {K : Type u} [Field K] {Y Z : Scheme.{u}} {y : Y ⟶ Spec (.of K)} {ξ : Z ⟶ Y}

private lemma finite_support (hy : IsReducedCurveFamily y) (hξ : IsCurveNormalization ξ) :
    HasFiniteClosedSupport (normalizationQuotient ξ) := by
  have := hy.1.isProper
  have : AlgebraicGeometry.IsNoetherian Y := isNoetherian_of_locallyOfFiniteType y
  let s := genericPoint (Spec (.of K))
  have := isIso_fromSpecResidueField_of_field K s
  have : IsIso (y.fiberι s) := by
    change IsIso (pullback.fst y ((Spec (.of K)).fromSpecResidueField s))
    infer_instance
  have hd : topologicalKrullDim Y = 1 := by
    exact (le_antisymm (inv (y.fiberι s)).topologicalKrullDim_le_of_locallyQuasiFinite
      (y.fiberι s).topologicalKrullDim_le_of_locallyQuasiFinite).trans (hy.2.2 s).2
  obtain ⟨hf, _, U, hU, _, hi⟩ := hξ
  refine HasFiniteClosedSupport.of_subset (SimultaneousNormalization.finite_compl hd U hU)
    (SimultaneousNormalization.closed_compl hd U hU) ?_
  intro x hx hxU
  apply NormalizationQuotient.outside_support ξ U x hxU
  rw [Scheme.IdealSheafData.range_subschemeι, NormalizationQuotient.supportIdeal,
    ← Scheme.Modules.supp_eq_support_schemeTheoreticSupport,
    SheafOfModules.mem_supp_iff_nontrivial_stalk]
  exact mem_stalkSupport_iff_nontrivial.mp hx

variable {G : Type v} [Group G] (ρ : G →* Aut Y)

private lemma stable_support [Finite G] (hy : IsReducedCurveFamily y) (hξ : IsCurveNormalization ξ) :
    ∃ S : Finset Y, (∀ x ∈ S, IsClosed ({x} : Set Y)) ∧
      stalkSupport (normalizationQuotient ξ) ⊆ S ∧
      ∀ g : G, ∀ x ∈ S, (ρ g).asIso.hom x ∈ S := by
  classical
  obtain ⟨hf, hc⟩ := finite_support hy hξ
  let T := stalkSupport (normalizationQuotient ξ)
  let S := ⋃ g : G, (ρ g).asIso.hom '' T
  have hs : S.Finite := Set.finite_iUnion (fun g => hf.image (ρ g).asIso.hom)
  refine ⟨hs.toFinset, ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.Finite.coe_toFinset]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨g, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
    rw [← Set.image_singleton]
    exact (ρ g).asIso.hom.isClosedMap _ (hc z hz)
  · intro x hx
    refine Set.mem_iUnion.mpr ⟨1, x, hx, ?_⟩
    rw [map_one]; rfl
  · intro g x hx
    obtain ⟨k, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
    refine Set.mem_iUnion.mpr ⟨g*k, z, hz, ?_⟩
    rw [map_mul, Aut.mul_asIso, Iso.trans_hom]
    rfl

variable {D : Type w} [Group D] (δ : G →* D)

/-- A label on each orbit, after choosing its origin. Only the stabilizers of
closed points need to be killed by the quotient map. -/
private lemma orbit_labels
    (hs : ∀ (x : Y), IsClosed ({x} : Set Y) → ∀ g, (ρ g).asIso.hom x = x → δ g = 1) :
    ∃ l : Y → D, ∀ (x : Y), IsClosed ({x} : Set Y) → ∀ g,
      l ((ρ g).asIso.hom x) = δ g * l x := by
  let orb (x : Y) : {s : Set Y // s.Nonempty} :=
    ⟨Set.range (fun g => (ρ g).asIso.hom x), Set.range_nonempty _⟩
  have prod (g h : G) (x : Y) : (ρ (g*h)).asIso.hom x = (ρ g).asIso.hom ((ρ h).asIso.hom x) := by
    rw [map_mul, Aut.mul_asIso, Iso.trans_hom]; rfl
  have ho (g : G) (x : Y) : orb ((ρ g).asIso.hom x) = orb x := by
    apply Subtype.ext
    ext z
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h*g, prod h g x⟩
    · rintro ⟨h, rfl⟩
      refine ⟨h*g⁻¹, ?_⟩
      dsimp only
      rw [← prod, inv_mul_cancel_right]
  let rep (s : {s : Set Y // s.Nonempty}) := s.2.choose
  have hrep (x : Y) : ∃ g, (ρ g).asIso.hom x = rep (orb x) := (orb x).2.choose_spec
  choose a ha using hrep
  refine ⟨fun x => (δ (a x))⁻¹, fun x hx g => ?_⟩
  let b := a ((ρ g).asIso.hom x)
  have he : (ρ (b*g)).asIso.hom x = (ρ (a x)).asIso.hom x := by
    rw [prod, ha, ho, ha]
  have hst := hs x hx ((a x)⁻¹ * (b*g)) (by
    rw [prod, he, ← prod, inv_mul_cancel, map_one]; rfl)
  rw [map_mul, map_inv, inv_mul_eq_one, map_mul] at hst
  change (δ b)⁻¹ = δ g * (δ (a x))⁻¹
  rw [hst, mul_inv_rev, mul_inv_cancel_left]

private lemma closed_stabilizer [IsAlgClosed K] (hy : IsReducedCurveFamily y)
    (hρ : ∀ g, (ρ g).asIso.hom ≫ y = y)
    (h : ∀ p : Spec (.of K) ⟶ Y, p ≫ y = 𝟙 _ → ∀ g, p ≫ (ρ g).asIso.hom = p → δ g = 1)
    (x : Y) (hx : IsClosed ({x} : Set Y)) (g : G) (hg : (ρ g).asIso.hom x = x) : δ g = 1 := by
  have := hy.1.isProper
  apply h (pointOfClosedPoint y x hx) (pointOfClosedPoint_comp y x hx) g
  exact ext_of_apply_closedPoint_eq y (by simp [hρ]) (pointOfClosedPoint_comp y x hx)
    (by simp [hg])

/-- Transport of sections only uses the restriction to the image open. -/
private lemma pull_restrict {f : Y ⟶ Y} {p : Z ⟶ Z} (h : p ≫ ξ = ξ ≫ f) (hy : f ≫ y = y)
    (U V : Y.Opens) (he : U = f ⁻¹ᵁ V) (s t : Sections y ξ)
    (hst : (sectionsRestrict y (normalizationQuotient ξ) V).hom s =
      (sectionsRestrict y (normalizationQuotient ξ) V).hom t) :
    (sectionsRestrict y (normalizationQuotient ξ) U).hom (linear h hy s) =
      (sectionsRestrict y (normalizationQuotient ξ) U).hom (linear h hy t) := by
  let M := normalizationQuotient ξ
  let φ := normalizationQuotientTransport ξ ξ f p h
  have w (x : Sections y ξ) (W : Y.Opens) :
      M.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ W ≤ ⊤)).op (linear h hy x) =
        φ.app W (M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op x) :=
    (NatTrans.naturality_apply φ.mapPresheaf (homOfLE (le_top : W ≤ ⊤)).op x).symm
  have H (W : Y.Opens) (eq : W = V) :
      M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s =
        M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op t := by
    rw [eq, ← Scheme.Opens.ι_image_top V]
    exact hst
  change M.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op (linear h hy s) =
    M.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op (linear h hy t)
  rw [Scheme.Opens.ι_image_top, he, w, w, H V rfl]

private lemma isolated_opens (S : Finset Y) (hc : ∀ x ∈ S, IsClosed ({x} : Set Y))
    (hs : ∀ g : G, ∀ x ∈ S, (ρ g).asIso.hom x ∈ S) :
    ∃ V : Y → Y.Opens, (∀ x ∈ S, x ∈ V x) ∧ (∀ x ∈ S, ∀ z ∈ S, z ∈ V x → z = x) ∧
      ∀ g : G, ∀ x, V x = (ρ g).asIso.hom ⁻¹ᵁ (V ((ρ g).asIso.hom x)) := by
  classical
  let V (x : Y) : Y.Opens := ⟨(↑(S.erase x) : Set Y)ᶜ,
    (isClosed_finset_of_isClosed_singleton _ (fun z hz => hc z (Finset.mem_of_mem_erase hz))).isOpen_compl⟩
  have hV (x z : Y) : z ∈ V x ↔ (z ∈ S → z = x) := by
    change z ∉ S.erase x ↔ _
    rw [Finset.mem_erase]; tauto
  refine ⟨V, fun x _ => (hV _ _).mpr fun _ => rfl, fun x _ z hz h => (hV x z).mp h hz, ?_⟩
  intro g x
  ext z
  change z ∈ V x ↔ (ρ g).asIso.hom z ∈ V ((ρ g).asIso.hom x)
  rw [hV, hV, (ρ g).asIso.hom.isOpenEmbedding.injective.eq_iff]
  have he : (ρ g).asIso.hom z ∈ S ↔ z ∈ S := by
    refine ⟨fun hz => ?_, hs g z⟩
    have t := hs g⁻¹ _ hz
    rw [← Scheme.Hom.comp_apply, ← Iso.trans_hom, ← Aut.mul_asIso, ← map_mul, inv_mul_cancel,
      map_one] at t
    exact t
  rw [he]

/-- The sections of the normalization quotient admit a system of orthogonal
projections permuted by the group through its action on the labels. -/
theorem deck_projections [Finite G] [Fintype D] [IsAlgClosed K]
    (hy : IsReducedCurveFamily y) (hξ : IsCurveNormalization ξ)
    (σ : G →* Aut Z) (hσ : ∀ g, (σ g).asIso.hom ≫ ξ = ξ ≫ (ρ g).asIso.hom)
    (hρ : ∀ g, (ρ g).asIso.hom ≫ y = y)
    (h : ∀ p : Spec (.of K) ⟶ Y, p ≫ y = 𝟙 _ → ∀ g, p ≫ (ρ g).asIso.hom = p → δ g = 1) :
    let a (g : G) := linear (hσ g⁻¹) (hρ g⁻¹)
    ∃ e : D → Sections y ξ →ₗ[K] Sections y ξ,
      (∀ s, ∑ d, e d s = s) ∧ (∀ d i, d ≠ i → ∀ s, e d (e i s) = 0) ∧
      (∀ g d s, a g (e d s) = e (δ g * d) (a g s)) := by
  classical
  obtain ⟨S, hc, ht, hs⟩ := stable_support ρ hy hξ
  obtain ⟨V, hv, hi, hw⟩ := isolated_opens ρ S hc hs
  obtain ⟨l, hl⟩ := orbit_labels ρ δ (closed_stabilizer ρ δ hy hρ h)
  let Q := normalizationQuotient ξ
  let E := LinearEquiv.ofBijective (sectionsRestrictPi y Q S V)
    (sectionsRestrictPi_bijective y Q S hc ht V hv hi)
  let r (x : Y) := (sectionsRestrict y Q (V x)).hom
  have ext (s t : Sections y ξ) (h : ∀ x ∈ S, r x s = r x t) : s = t :=
    E.injective (funext fun x => h x x.2)
  let e (d : D) : Sections y ξ →ₗ[K] Sections y ξ := E.symm.toLinearMap ∘ₗ
    LinearMap.pi fun x : S => if l x = d then r x else 0
  have he (d : D) (s : Sections y ξ) (x : Y) (hx : x ∈ S) :
      r x (e d s) = if l x = d then r x s else 0 := by
    have t := congrFun (E.apply_symm_apply (LinearMap.pi
      (fun x : S => if l x = d then r x else 0) s)) (⟨x, hx⟩ : S)
    change r x (e d s) = (if l x = d then r x else 0) s at t
    rw [t]
    split <;> rfl
  refine ⟨e, ?_, ?_, ?_⟩
  · intro s
    apply ext
    intro x hx
    rw [map_sum]
    simp only [he _ _ x hx, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · intro d i hdi s
    apply ext
    intro x hx
    rw [he _ _ x hx, he _ _ x hx, map_zero]
    split
    · next h => rw [h, ite_eq_right hdi]
    · rfl
  · intro g d s
    apply ext
    intro x hx
    rw [he _ _ x hx]
    let z := (ρ g⁻¹).asIso.hom x
    have hz := hs g⁻¹ x hx
    have key : l z = d ↔ l x = δ g * d := by
      unfold z
      rw [hl x (hc x hx), map_inv, inv_mul_eq_iff_eq_mul]
    split
    · next h =>
        apply pull_restrict _ _ _ _ (hw g⁻¹ x)
        exact (he d s z hz).trans (ite_eq_left (key.mpr h))
    · next h =>
        have hlz : r z (e d s) = r z 0 := by
          rw [he _ _ z hz, ite_eq_right (mt key.mp h), map_zero]
        exact (pull_restrict (hσ g⁻¹) (hρ g⁻¹) _ _ (hw g⁻¹ x) _ _ hlz).trans
          (by rw [map_zero, map_zero])

end Langlands.AlgebraicGeometry.Defect
