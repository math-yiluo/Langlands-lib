import Langlands.Stabilization.Local.WeilAbelianization
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Algebra.AlgebraicCard
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Abelianization on a splitting kernel by finite-level approximation -/

namespace Langlands.Stabilization.Local.WeilAbelianization

open Langlands.Global ClassFieldTheory.Global WeilLocalization Topology Filter

universe u v

attribute [local instance] FiniteGaloisLayer.galoisTopology

variable {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
  {Ω : Type u} [Field Ω] [Algebra F Ω] {h : FundamentalClass.Restriction c}
  (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)

private theorem countable_layers (F Ω : Type u) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] :
    Countable (FiniteGaloisIntermediateField F Ω) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable {x : Ω // IsAlgebraic F x} := Algebraic.countable F Ω
  have gen (K : FiniteGaloisIntermediateField F Ω) :
      ∃ x : {x : Ω // IsAlgebraic F x}, IntermediateField.adjoin F {x.val} = K.toIntermediateField := by
    obtain ⟨x, hx⟩ := Field.exists_primitive_element F K
    refine ⟨⟨x.val, IsAlgebraic.algHom K.toIntermediateField.val (Algebra.IsAlgebraic.isAlgebraic x)⟩, ?_⟩
    have he := congrArg (fun L : IntermediateField F K => L.map K.toIntermediateField.val) hx
    simp only [IntermediateField.adjoin_map, Set.image_singleton] at he
    refine he.trans ?_
    ext y
    exact ⟨fun ⟨z, _, hz⟩ => hz ▸ z.property, fun hy => ⟨⟨y, hy⟩, trivial, rfl⟩⟩
  choose x hx using gen
  apply Function.Injective.countable (f := x)
  intro K L he
  have he' : K.toIntermediateField = L.toIntermediateField := by rw [← hx, ← hx, he]
  exact le_antisymm ((FiniteGaloisIntermediateField.le_iff K L).mpr he'.le)
    ((FiniteGaloisIntermediateField.le_iff L K).mpr he'.ge)

/-- Successive lifting up a countable cofinal tower gives compatible lifts at every level. -/
theorem level_surjective : Function.Surjective (S.toLevel E) := by
  classical
  intro t
  have := countable_layers F Ω
  obtain ⟨K, hK, ht⟩ := exists_seq_monotone_tendsto_atTop_atTop (FiniteGaloisIntermediateField F Ω)
  let L := fun n => E ⊔ K n
  have hL : Monotone L := fun _ _ h => sup_le_sup_left (hK h) E
  have hE : E ≤ L 0 := le_sup_left
  obtain ⟨t₀, ht₀⟩ := S.surjective_map hE t
  let step := fun n (s : RelativeWeilGroup c F (L n)) =>
    (S.surjective_map (hL (Nat.le_succ n)) s).choose
  let y : ∀ n, RelativeWeilGroup c F (L n) := Nat.rec t₀ step
  have hy (n m : ℕ) (hnm : n ≤ m) : S.map (hL hnm) (y m) = y n := by
    induction m, hnm using Nat.le_induction with
    | base => exact S.map_self _ _
    | succ m hnm ih =>
      rw [← S.map_map (hL hnm) (hL (Nat.le_succ m))]
      have e : S.map (hL (Nat.le_succ m)) (y (m+1)) = y m :=
        (S.surjective_map (hL (Nat.le_succ m)) (y m)).choose_spec
      rw [e, ih]
  have hc (J : FiniteGaloisIntermediateField F Ω) : ∃ n, J ≤ L n := by
    obtain ⟨n, hn⟩ := (ht.eventually (eventually_ge_atTop J)).exists
    exact ⟨n, hn.trans le_sup_right⟩
  choose j hj using hc
  let x := fun J => S.map (hj J) (y (j J))
  have hx (J) (m : ℕ) (hm : J ≤ L m) : x J = S.map hm (y m) := by
    let k := max (j J) m
    have h₁ : j J ≤ k := le_max_left _ _
    have h₂ : m ≤ k := le_max_right _ _
    unfold x
    rw [← hy _ _ h₁, ← hy m _ h₂, S.map_map, S.map_map]
  have hmem : x ∈ S.weilSubgroup := by
    intro J J' hJJ'
    exact (S.map_map hJJ' (hj J') (y (j J'))).trans (hx J (j J') (hJJ'.trans (hj J'))).symm
  exact ⟨⟨x, hmem⟩, (hx E 0 hE).trans ht₀⟩

/-- A neighbourhood may be shrunk to a cylinder at one level containing `E`. -/
private theorem cylinder {U : Set S.WeilGroup} (hU : IsOpen U) {x : S.WeilGroup} (hx : x ∈ U) :
    ∃ L : FiniteGaloisIntermediateField F Ω, E ≤ L ∧
      ∃ V : Set (RelativeWeilGroup c F L), IsOpen V ∧ S.toLevel L x ∈ V ∧
        S.toLevel L ⁻¹' V ⊆ U := by
  classical
  obtain ⟨O, ho, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp ho x.val hx
  let L := E ⊔ I.sup id
  have hi (J) (hj : J ∈ I) : J ≤ L := le_sup_of_le_right (Finset.le_sup (f := id) hj)
  let V := ⋂ (J : I), (S.map (hi J.val J.property)) ⁻¹' t J.val
  refine ⟨L, le_sup_left, V, isOpen_iInter_of_finite (fun J =>
    (ht J.val J.property).1.preimage (S.map _).continuous), ?_, ?_⟩
  · apply Set.mem_iInter.mpr
    intro J
    rw [Set.mem_preimage, S.map_toLevel]
    exact (ht J.val J.property).2
  · intro y hy
    apply hsub
    intro J hj
    have e := Set.mem_iInter.mp (show S.toLevel L y ∈ V from hy) ⟨J, hj⟩
    rw [Set.mem_preimage, S.map_toLevel] at e
    exact e

theorem level_open : IsOpenQuotientMap (S.toLevel E) := by
  refine ⟨level_surjective S E, (S.toLevel E).continuous, ?_⟩
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨L, hEL, V, ho, hxV, hsub⟩ := cylinder S E hU hx
  let := FiniteGaloisLayer.algebra hEL
  have := FiniteGaloisLayer.isScalarTower hEL
  refine ⟨S.map hEL '' V, ?_, (S.isWeilMap hEL).isOpenMap _ ho, _, hxV, S.map_toLevel hEL x⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨w, rfl⟩ := level_surjective S L t
  exact ⟨w, hsub ht, (S.map_toLevel hEL w).symm⟩

theorem classes_open : IsOpenQuotientMap (toClasses S E) := by
  let B := RelativeWeilGroup.ideleClassSubgroup c F E
  have eq (x : S.WeilGroup) : x ∈ (projection S E).ker ↔ S.toLevel E x ∈ B := by
    rw [show B = (RelativeWeilGroup.projection c F E).ker from RelativeWeilGroup.exact c F E]
    rfl
  have hop : IsOpenQuotientMap (toSubgroup S E) := by
    refine ⟨?_, (toSubgroup S E).continuous, ?_⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := level_surjective S E y
      exact ⟨⟨x, (eq x).mpr hy⟩, rfl⟩
    · intro U hU
      obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hU
      have he : toSubgroup S E '' (Subtype.val ⁻¹' V) =
          Subtype.val ⁻¹' (S.toLevel E '' V) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x.val, hx, rfl⟩
        · rintro ⟨x, hx, hxy⟩
          exact ⟨⟨x, (eq x).mpr (hxy.symm ▸ y.property)⟩, hx, Subtype.ext hxy⟩
      rw [he]
      exact ((level_open S E).isOpenMap _ hv).preimage continuous_subtype_val
  exact (RelativeWeilGroup.ideleClassSubgroupEquiv c F E).toHomeomorph.isOpenQuotientMap.comp hop

private theorem mem_classes_kernel (x : (projection S E).ker) :
    x ∈ (toClasses S E).toMonoidHom.ker ↔ S.toLevel E x.val = 1 := by
  change toClasses S E x = 1 ↔ _
  rw [← (RelativeWeilGroup.inclusion_injective c F E).eq_iff,
    inclusion_toClasses, map_one]

private theorem closed_classes_kernel :
    IsClosed ((toClasses S E).toMonoidHom.ker : Set (projection S E).ker) := by
  let := FiniteGaloisLayer.algebra (le_refl E)
  have := FiniteGaloisLayer.isScalarTower (le_refl E)
  have he : ((toClasses S E).toMonoidHom.ker : Set (projection S E).ker) =
      (S.toLevel E ∘ Subtype.val) ⁻¹'
        (RelativeWeilGroup.levelCommutatorClosure c F E E : Set _) := by
    ext x
    rw [← (S.isWeilMap (le_refl E)).ker_eq]
    change x ∈ (toClasses S E).toMonoidHom.ker ↔ S.map (le_refl E) (S.toLevel E x.val) = 1
    rw [mem_classes_kernel, S.map_self]
  rw [he]
  exact (Subgroup.isClosed_topologicalClosure _).preimage
    ((S.toLevel E).continuous.comp continuous_subtype_val)

theorem classes_kernel :
    (toClasses S E).toMonoidHom.ker = (commutator (projection S E).ker).topologicalClosure := by
  apply le_antisymm
  · intro x hx
    apply mem_closure_iff.mpr
    intro U hU hxU
    obtain ⟨O, ho, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨L, hEL, V, hv, hxV, hs⟩ := cylinder S E ho (show x.val ∈ O from hxU)
    let := FiniteGaloisLayer.algebra hEL
    have := FiniteGaloisLayer.isScalarTower hEL
    let f := (S.levelHom L).comp (projection S E).ker.subtype
    have hr : f.range = RelativeWeilGroup.levelSubgroup c F E L := by
      rw [(S.isWeilMap hEL).levelSubgroup_eq_comap, RelativeWeilGroup.exact]
      ext z
      constructor
      · rintro ⟨y, rfl⟩
        change (RelativeWeilGroup.projection c F E) (S.map hEL (S.toLevel L y.val)) = 1
        rw [S.map_toLevel]
        exact y.property
      · obtain ⟨y, rfl⟩ := level_surjective S L z
        change (RelativeWeilGroup.projection c F E) (S.map hEL (S.toLevel L y)) = 1 → _
        rw [S.map_toLevel]
        exact fun hy => ⟨⟨y, hy⟩, rfl⟩
    have hcl : S.toLevel L x.val ∈
        ((commutator (projection S E).ker).map f).topologicalClosure := by
      rw [map_commutator_eq, hr]
      change _ ∈ RelativeWeilGroup.levelCommutatorClosure c F E L
      rw [← (S.isWeilMap hEL).ker_eq]
      change S.map hEL (S.toLevel L x.val) = 1
      rw [S.map_toLevel]
      exact (mem_classes_kernel S E x).mp hx
    obtain ⟨_, hy, y, hym, rfl⟩ := mem_closure_iff.mp hcl V hv hxV
    exact ⟨y, hs hy, hym⟩
  · have : IsMulCommutative (IdeleClasses E) := IsMulCommutative.of_comm fun a b => mul_comm a b
    exact Subgroup.topologicalClosure_minimal _
      (Abelianization.commutator_subset_ker (toClasses S E).toMonoidHom)
      (closed_classes_kernel S E)

theorem descend {A : Type v} [CommGroup A] [TopologicalSpace A] [T2Space A]
    (χ : (projection S E).ker →ₜ* A) :
    ∃! ψ : IdeleClasses E →ₜ* A, ψ.comp (toClasses S E) = χ := by
  have hk : (toClasses S E).toMonoidHom.ker ≤ χ.toMonoidHom.ker := by
    rw [classes_kernel]
    exact Subgroup.topologicalClosure_minimal _
      (Abelianization.commutator_subset_ker χ.toMonoidHom)
      (isClosed_eq χ.continuous continuous_const)
  have hq := classes_open S E
  let e := (toClasses S E).toMonoidHom.liftOfSurjective (G₃ := A) hq.surjective
  let ψ := e ⟨χ.toMonoidHom, hk⟩
  have he : ψ.comp (toClasses S E).toMonoidHom = χ.toMonoidHom :=
    congrArg Subtype.val (e.symm_apply_apply ⟨χ.toMonoidHom, hk⟩)
  have hc : Continuous ψ := by
    apply hq.isQuotientMap.continuous_iff.mpr
    change Continuous (ψ.comp (toClasses S E).toMonoidHom)
    rw [he]
    exact χ.continuous
  refine ⟨⟨ψ, hc⟩, ?_, ?_⟩
  · ext x
    exact DFunLike.congr_fun he x
  · intro φ hφ
    ext z
    obtain ⟨x, rfl⟩ := hq.surjective z
    exact (DFunLike.congr_fun hφ x).trans (DFunLike.congr_fun he x).symm

theorem abelianization : Statement.{u,v} := by
  intro c F _ _ Ω _ _ h S E
  exact ⟨level_open S E, classes_open S E, classes_kernel S E, fun χ => descend S E χ⟩

end Langlands.Stabilization.Local.WeilAbelianization
