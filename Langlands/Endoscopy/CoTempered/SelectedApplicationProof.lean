import Langlands.Endoscopy.CoTempered.SelectedApplication
import Langlands.Endoscopy.GenericIntertwining.FlagRepresentativesProof
import Langlands.Endoscopy.GenericIntertwining.SelectedNonvanishingProof
import Langlands.Endoscopy.Classical.SplitBCParabolic
import Langlands.Group.GL.BlockIwahoriBasis
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Group.GL.UpperUnipotentCompactContainmentProof
import Langlands.Representation.Aubert.General.JacquetCokernelTransport
import Langlands.Representation.Classification.Cosocle
import Langlands.Representation.Classification.HeadDetectingCount
import Langlands.Representation.Filtration.ExactFunctorMultiplicityOne
import Langlands.Representation.Filtration.IrreducibleMultiplicityProof
import Langlands.Representation.Filtration.MultiplicityTransportProof

/-! # Jacquet multiplicities and nonvanishing on the selected induction -/

noncomputable section
open CategoryTheory MeasureTheory
open scoped Classical
namespace Langlands.Endoscopy.CoTempered
open Aubert.General GenericIntertwining
universe u g r i o

namespace SelectedApplicationProof

section
open SelfDualBlocks
open scoped Langlands.PadicField.CanonicalLocalField
open GeneralLinear _root_.Topology
open scoped Topology
variable {G : Type g} [Group G] [TopologicalSpace G] {D E : Parabolic G}
  {w : Lift D E} {Q B : Subgroup G}
  {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p} {n : ℕ} {q : Fin n → ℤ}

/-- Block factorization on small open subgroups gives the open cell in the embedded group. -/
private theorem matrix_cell (ρ : G →* GeneralLinear n K.Carrier)
    (hρ : IsEmbedding ρ) (hq : Monotone q)
    (hclosed : CellCriteria.FactorClosed ρ.range ((shape q).parabolic K.Carrier)
      ((shape q).oppositeUnipotentSubgroup K.Carrier))
    (hQ : ∀ x : G, x ∈ Q ↔ ρ x ∈ (shape q).parabolic K.Carrier)
    (hB : ∀ x : G, x ∈ B ↔ ρ x ∈ (shape q).oppositeUnipotentSubgroup K.Carrier) :
    IsOpenEmbedding (fun z : Q × B => (z.1 : G) * (z.2 : G)) := by
  have h := CellCriteria.isOpenEmbedding_mul_comap
    (parabolic_inf_oppositeUnipotentSubgroup K.Carrier hq) hclosed (by
      intro U hU
      obtain ⟨L, -, hLU, hL⟩ := (shape q).exists_compactOpenSubgroup_hasBlockIwahoriFactorization
        K.canonicalTopologicalData hU
      refine ⟨L.toSubgroup, L.isOpen, hLU, fun k hk => ?_⟩
      obtain ⟨⟨x, y, z⟩, hxyz⟩ := hL.1.2 ⟨k⁻¹, L.toSubgroup.inv_mem hk⟩
      have he : k⁻¹ = x.val * y.val * z.val := by
        simpa using (congrArg Subtype.val hxyz).symm
      refine ⟨z.val⁻¹ * y.val⁻¹, ?_, x.val⁻¹, ?_, ?_, ?_, ?_⟩
      · exact Subgroup.mul_mem _
          (Subgroup.inv_mem _ ((shape q).unipotentSubgroup_le_parabolic K.Carrier z.2.2))
          (Subgroup.inv_mem _ ((shape q).leviSubgroup_le_parabolic K.Carrier y.2.2))
      · exact Subgroup.inv_mem _ x.2.2
      · exact L.toSubgroup.mul_mem (L.toSubgroup.inv_mem z.2.1) (L.toSubgroup.inv_mem y.2.1)
      · exact L.toSubgroup.inv_mem x.2.1
      · simpa only [inv_inv, mul_inv_rev, mul_assoc] using congrArg Inv.inv he)
  let e : G ≃ₜ ρ.range := hρ.toHomeomorph
  let eQ : Q ≃ₜ ((shape q).parabolic K.Carrier).comap ρ.range.subtype := e.subtype hQ
  let eB : B ≃ₜ ((shape q).oppositeUnipotentSubgroup K.Carrier).comap ρ.range.subtype :=
    e.subtype hB
  apply (e.comp_isOpenEmbedding_iff).mp
  convert h.comp (eQ.prodCongr eB).isOpenEmbedding using 1
  funext z
  exact Subtype.ext (map_mul ρ _ _)

private theorem compact_opposite (ρ : G →* GeneralLinear n K.Carrier)
    (hρ : IsClosedEmbedding ρ) (hq : Monotone q)
    (hB : ∀ x : G, x ∈ B ↔ ρ x ∈ (shape q).oppositeUnipotentSubgroup K.Carrier) :
    Jacquet.Localization.IsLimitOfCompactSubgroups B := by
  have hBcl : IsClosed (B : Set G) := by
    rw [show (B : Set G) = ρ ⁻¹' ((shape q).oppositeUnipotentSubgroup K.Carrier :
      Set (GeneralLinear n K.Carrier)) from Set.ext hB]
    exact ((shape q).isClosed_oppositeUnipotentSubgroup K.Carrier).preimage hρ.continuous
  let j := (inverseTranspose n K.Carrier).toMonoidHom.comp (ρ.comp B.subtype)
  have hj : IsClosedEmbedding j :=
    (inverseTransposeContinuous n K.Carrier).toHomeomorph.isClosedEmbedding.comp
      (hρ.comp hBcl.isClosedEmbedding_subtypeVal)
  let f := j.codRestrict (upperUnipotent n K.Carrier) (fun x =>
    SplitBC.unipotentSubgroup_le_upperUnipotent hq
      (inverseTranspose_mem_unipotentSubgroup hq ((hB x).mp x.property)))
  have hf : Continuous f := hj.continuous.subtype_mk _
  intro C hC
  obtain ⟨L, hL, hCL⟩ := upperUnipotent_isLimitOfCompactSubgroups K
    K.canonicalTopologicalData n (f '' C) (hC.image hf)
  refine ⟨L.comap f, ?_, fun x hx => hCL ⟨x, hx, rfl⟩⟩
  have he : (L.comap f : Set B) = j ⁻¹' (Subtype.val '' (L : Set (upperUnipotent n K.Carrier))) := by
    ext x
    exact ⟨fun hx => ⟨f x, hx, rfl⟩, fun ⟨y, hy, he⟩ =>
      show f x ∈ L from (show y = f x from Subtype.ext he) ▸ hy⟩
  rw [he]
  exact hj.isCompact_preimage (hL.image continuous_subtype_val)

private theorem flags_geometry (h : ReorderingFlags.{u,g} w Q B) :
    SecondCountableTopology G ∧ IsClosed (Q : Set G) ∧
    Jacquet.Localization.IsLimitOfCompactSubgroups B ∧
    IsOpenEmbedding (fun z : Q × B => (z.1 : G) * (z.2 : G)) ∧
    Lift.OrderedRadicals.{g,u} w B := by
  obtain ⟨p, _, K, n, ρ, q, s, t, b, a, hρ, hq, hcoarse, hs, ht, hclosed, hQ, hB,
    hD, hE⟩ := h
  have := LocalFieldTopology.generalLinear_secondCountableTopology K.Carrier n
  refine ⟨hρ.isEmbedding.secondCountableTopology, ?_, compact_opposite ρ hρ hq hB,
    matrix_cell ρ hρ.isEmbedding hq hclosed hQ hB,
    K.Carrier, inferInstance, n, ρ, q, s, t, hq, ?_, hclosed, hB, hD, hE⟩
  · rw [show (Q : Set G) = ρ ⁻¹' ((shape q).parabolic K.Carrier :
      Set (GeneralLinear n K.Carrier)) from Set.ext hQ]
    exact ((shape q).isClosed_parabolic K.Carrier).preimage hρ.continuous
  · intro i j hij hqij
    apply hs i j
    rcases (hcoarse i j hqij).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq.symm, (ht i j hij).resolve_right (not_lt.mpr heq.ge)⟩

end

variable {H : Type g} [Group H]

private theorem simple_nontrivial {A : Rep.{r} ℂ H} (h : Representation.IsIrreducible A.ρ) :
    Nontrivial A := by
  have := (Representation.irreducible_iff_isSimpleModule_asModule A.ρ).mp h
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) A.ρ.asModule

private theorem simple_count {A : Rep.{r} ℂ H} (h : Representation.IsIrreducible A.ρ) :
    HasJordanHolderMultiplicity A A 1 :=
  (irreducibleMultiplicity.2 ℂ H A A h 1).mpr (Or.inl ⟨⟨Representation.Equiv.refl _⟩, rfl⟩)

private theorem different_scalars {A T : Rep.{r} ℂ H} (hT : Representation.IsIrreducible T.ρ)
    (e : A.ρ.Equiv T.ρ) (z : H) (x y : ℂ) (hne : ‖x‖ ≠ ‖y‖)
    (hx : ∀ v, A.ρ z v = x • v) (hy : ∀ v, T.ρ z v = y • v) : False := by
  let := simple_nontrivial hT
  obtain ⟨u, hu⟩ := exists_ne (0 : T)
  obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective u
  have he := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap z v
  rw [hx, map_smul, hy] at he
  exact hne (congrArg norm (smul_left_injective ℂ hu he))

/-- All occurrences of the inducing representation come from the distinguished piece. -/
private theorem jacquet_count {A T : Rep.{r} ℂ H} (hT : Representation.IsIrreducible T.ρ)
    (hs : SeparatedJacquetPieces A T) : HasJordanHolderMultiplicity A T 1 := by
  obtain ⟨n, s, a, ha, hsep⟩ := hs
  let m : Fin n → ℕ := fun b => if b = a then 1 else 0
  have grade (b : Fin n) : HasJordanHolderMultiplicity (s.gradedRepresentation b) T (m b) := by
    by_cases hb : b = a
    · subst b
      have hm : m a = 1 := by simp [m]
      rw [hm]
      rcases ha with h | h
      · obtain ⟨e⟩ := h
        exact (equivJordanHolderMultiplicityTransport ℂ H (s.gradedRepresentation a) T T T e
          (Representation.Equiv.refl _) 1).mpr (simple_count hT)
      · obtain ⟨U, hU, hne, ⟨e⟩⟩ := h
        have h0 := (irreducibleMultiplicity.2 ℂ H U T hU 0).mpr (Or.inr ⟨hne, rfl⟩)
        exact (equivJordanHolderMultiplicityTransport ℂ H (s.gradedRepresentation a)
          (Rep.of (T.ρ.prod U.ρ)) T T e
          (Representation.Equiv.refl _) 1).mpr
          (jordanHolderProductAdditivity ℂ H T U T 1 0 (simple_count hT) h0)
    · obtain ⟨k, t, ht, hx⟩ := hsep b hb
      refine ⟨k, t, ht, ?_⟩
      have hm : m b = 0 := by simp [m, hb]
      rw [hm]
      apply Nat.card_eq_zero.mpr
      refine Or.inl ⟨?_⟩
      rintro ⟨j, ⟨e⟩⟩
      obtain ⟨z, x, y, hne, hx, hy⟩ := hx j
      exact different_scalars hT e z x y hne hx hy
  choose k t ht hm using grade
  obtain ⟨u, hu, he⟩ := jordanHolderFiltrationAdditivity ℂ H A T n s k m
    (fun b => ⟨t b, ht b, hm b⟩)
  exact ⟨_, u, hu, he.trans (by simp [m])⟩

private theorem transfer {A B T : Rep.{r} ℂ H} (h : HaveSameJordanHolderFactors A B)
    (m : ℕ) (hA : HasJordanHolderMultiplicity A T m) : HasJordanHolderMultiplicity B T m := by
  obtain ⟨n, s, t, hs, ht, e, he⟩ := h
  have hcount : s.factorMultiplicity T = t.factorMultiplicity T := by
    apply Nat.card_congr
    refine e.subtypeEquiv fun j => ?_
    obtain ⟨iso⟩ := he j
    exact ⟨fun ⟨f⟩ => ⟨iso.symm.trans f⟩, fun ⟨f⟩ => ⟨iso.trans f⟩⟩
  exact ⟨n, t, ht, hcount.symm.trans (HasJordanHolderMultiplicity.unique ⟨n, s, hs, rfl⟩ hA)⟩

/-- The simple quotient accounts for the full multiplicity in the split extension. -/
private theorem split_count {A P T : Rep.{r} ℂ H} (i : A.ρ.IntertwiningMap P.ρ)
    (s : P.ρ.IntertwiningMap A.ρ) (hs : Function.LeftInverse s i)
    (q : A.ρ.IntertwiningMap T.ρ) (hq : Function.Surjective q)
    (hT : Representation.IsIrreducible T.ρ) (hp : HasJordanHolderMultiplicity P T 1) :
    HasJordanHolderMultiplicity A T 1 ∧
      ∃ S : Subrepresentation P.ρ, IsCompl i.range S ∧
        HasJordanHolderMultiplicity (Rep.of S.toRepresentation) T 0 := by
  let K := Rep.of s.ker.toRepresentation
  let incl : K.ρ.IntertwiningMap P.ρ :=
    { toLinearMap := s.ker.toSubmodule.subtype
      isIntertwining' _ := rfl }
  obtain ⟨b, a, hb, ha, he⟩ := jordanHolderShortExactDecomposition ℂ H K P A T incl s
    (Submodule.injective_subtype _) hs.surjective (Submodule.range_subtype _) 1 hp
  obtain ⟨t, ht, hle⟩ := Langlands.Classification.HeadDetectingCount.exists_count_le_of_surjective
    T q hq ha
  have := ht.unique (simple_count hT)
  have ha1 : a = 1 := by omega
  have hb0 : b = 0 := by omega
  refine ⟨ha1 ▸ ha, s.ker, ?_, hb0 ▸ hb⟩
  constructor
  · apply disjoint_iff.mpr
    apply le_bot_iff.mp
    rintro _ ⟨⟨v, rfl⟩, h⟩
    have hv : v = 0 := (hs v).symm.trans h
    exact (Submodule.mem_bot ℂ).mpr (by rw [hv, map_zero])
  · apply codisjoint_iff.mpr
    apply top_le_iff.mp
    intro x _
    apply Submodule.mem_sup.mpr
    refine ⟨i (s x), ⟨s x, rfl⟩, x - i (s x), ?_, add_sub_cancel _ _⟩
    change s (x - i (s x)) = 0
    rw [map_sub, hs _, sub_self]

/-- Under second adjointness a simple quotient detects the inducing representation. -/
private theorem adjoint_subquotient {G : Type g} [Group G] [TopologicalSpace G]
    [TopologicalSpace H] {I : SmoothRep.{0,g,r} ℂ H ⥤ SmoothRep.{0,g,r} ℂ G}
    {J : SmoothRep.{0,g,r} ℂ G ⥤ SmoothRep.{0,g,r} ℂ H} (adj : I ⊣ J)
    {T : SmoothRep.{0,g,r} ℂ H} {π : SmoothRep.{0,g,r} ℂ G}
    (hT : T.IsIrreducible) (hπ : π.IsIrreducible)
    (p : (I.obj T).representation.IntertwiningMap π.representation) (hp : Function.Surjective p) :
    T.IsSubquotient (J.obj π) := by
  let := simple_nontrivial (A := π.obj) hπ
  obtain ⟨y, hy⟩ := exists_ne (0 : π)
  obtain ⟨x, rfl⟩ := hp y
  let f : I.obj T ⟶ π := SmoothRep.ofHom p
  have hf : f ≠ 0 := fun h => hy (congrArg (fun a : I.obj T ⟶ π => SmoothRep.hom a x) h)
  have hn : Nontrivial (I.obj T ⟶ π) := ⟨f, 0, hf⟩
  let := (adj.homEquiv T π).symm.nontrivial
  obtain ⟨j, hj⟩ := exists_ne (0 : T ⟶ J.obj π)
  have hj' : SmoothRep.hom j ≠ 0 := by
    intro h
    apply hj
    rw [← SmoothRep.ofHom_hom j, h]
    rfl
  let : Representation.IsIrreducible T.representation := hT
  exact SmoothRep.IsSubrepresentation.isSubquotient
    ⟨j, (Representation.IsIrreducible.injective_or_eq_zero (SmoothRep.hom j)).resolve_right hj'⟩

variable {D : StarData.{u,g,max g r,i,o}} (M : StarMaps D) (C : MainDiagram.Column M.P₂ D.I)

private theorem largest (D : StarData.{u,g,max g r,i,o})
    (hc : HasJordanHolderMultiplicity (Rep.of D.std.act) D.π.obj 1) : D.LargestProper := by
  obtain ⟨q, hq, hker⟩ := D.head
  refine ⟨q, hq, ?_⟩
  let A := SmoothRep.of D.std.act (Induction.smoothInduced_smooth _ _)
  obtain ⟨n, s, hs, _⟩ := hc
  have hfl : A.HasFiniteLength := LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength
    (A := A.obj) (n := n) ⟨s, hs⟩
  have : IsNoetherian (MonoidAlgebra ℂ D.G) A.representation.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hfl).1
  have hco : IsCoatomic (Subrepresentation A.representation) :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso
      (ρ := A.representation)).isCoatomic_iff.mpr inferInstance
  intro N hN
  obtain ⟨S, hS, hle⟩ := (hco.eq_top_or_exists_le_coatom N).resolve_left hN
  let B := SmoothRep.quotient A S
  let p : A.representation.IntertwiningMap B.representation := SmoothRep.hom (SmoothRep.mkQ A S)
  have hp : Function.Surjective p := SmoothRep.mkQ_surjective A S
  have hpker : p.ker = S := SetLike.ext fun x => Submodule.Quotient.mk_eq_zero _
  have hB : B.IsIrreducible := (Langlands.Classification.isIrreducible_iff_isCoatom_ker p hp).mpr
    (by rw [hpker]; exact hS)
  intro x hx
  change x ∈ q.toLinearMap.ker
  rw [← hker B hB p hp]
  change x ∈ p.ker
  rw [hpker]
  exact hle hx

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1600000 in
/-- Inducing the Levi projection splits the inclusion. Evaluating the Levi inclusion at
one gives the pointwise map for the nonvanishing criterion. -/
private theorem reorder_and_split (Q : Parabolic D.G) (B : Subgroup D.G)
    (h : M.Reordering C Q B) (hπ : D.π.IsIrreducible) :
    Jacquet.Localization.IsLimitOfCompactSubgroups B ∧
    (∃ s : M.P₂.act.IntertwiningMap D.std.act, Function.LeftInverse s M.into) ∧
      ∃ v, C.reorder (M.into v) ≠ 0 := by
  let := D.nonarchimedean
  obtain ⟨O, S, π, T, i, p, E, w, m, hm, μ, hfin, hpos, J, e₂, e₁, e, c, hM, hflags,
    hJ, hip, hi, hc, he⟩ := h
  obtain ⟨hsc, hcl, hcompact, ho, hr⟩ := flags_geometry hflags
  specialize hi hsc
  refine ⟨hcompact, ?_⟩
  let F : Parabolic D.G := ⟨S.P, S.M, S.N, S.split, S.closed⟩
  let I := normalizedInductionFunctor.{g,max g r} O.split O.closedRadical
  constructor
  · let s := e.toIntertwiningMap.comp ((SmoothRep.hom (I.map p)).comp
      ((S.expand π).toIntertwiningMap.comp e₂.toIntertwiningMap))
    refine ⟨s, ?_⟩
    intro v
    obtain ⟨f, rfl⟩ := e.toLinearEquiv.surjective v
    change e (SmoothRep.hom (I.map p) (S.expand π (e₂ (M.into (e f))))) = e f
    rw [hi]
    change e (SmoothRep.hom (I.map i ≫ I.map p) f) = e f
    rw [← I.map_comp, hip, I.map_id]
    rfl
  let j := e₂.toIntertwiningMap.comp (M.into.comp e.toIntertwiningMap)
  let L : T →ₗ[ℂ] π :=
    { toFun := fun v => (SmoothRep.hom i v).1.1 1
      map_add' := by intro a b; rw [map_add]; rfl
      map_smul' := by intro a b; rw [map_smul]; rfl }
  have hL (f : I.obj T) (x : D.G) :
      F.eval π.representation (j f) x = L (f.1.1 x) := by
    change (e₂ (M.into (e f))).1.1 x = _
    rw [← S.slice_one π _ x]
    change (S.expand π (e₂ (M.into (e f)))).1.1 x |>.1.1 1 = _
    rw [hi]
    rfl
  have hj : j ≠ 0 := by
    let := simple_nontrivial (A := D.π.obj) hπ
    obtain ⟨q, hq, _⟩ := D.head
    obtain ⟨y, hy⟩ := exists_ne (0 : D.π)
    obtain ⟨x, rfl⟩ := hq y
    have hinj : Function.Injective j := e₂.toLinearEquiv.injective.comp
      (M.injective.comp e.toLinearEquiv.injective)
    intro hz
    obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective x
    have hv : v = 0 := hinj (by rw [hz]; rfl)
    exact hy (by rw [hv, map_zero, map_zero])
  have hN : F.N ≤ Q.P := S.split.unipotent_le.trans S.parabolic_le
  obtain ⟨f, hf⟩ := selectedNonvanishing F E w π hM μ J hJ Q.P B hN hcl ho
    (flagRepresentatives w B hr)
    (inducingRepresentation O.split O.closedRadical T) j L hj hL c hc
  refine ⟨e f, fun hz => hf ?_⟩
  change c • J (e₂ (M.into (e f))) = 0
  rw [← he, hz]
  exact map_zero e₁.toLinearEquiv

end SelectedApplicationProof

open SelectedApplicationProof in
set_option maxHeartbeats 1200000 in
/-- Derive the image hypotheses of the selected standard module argument in
AGIKMS Lemma 6.4.3(1) from the Jacquet filtration and the reordering integral. -/
theorem selectedApplication : SelectedApplicationStatement.{u,g,r,i,o} := by
  intro D M C Q B hJac hR hmatch
  let := D.nonarchimedean
  obtain ⟨_, P', op, hB, T, hT, ⟨e⟩, ⟨adj⟩, hpieces⟩ := hJac
  let J := jacquetFunctor.{g,max g r} op hB
  have hπ : Representation.IsIrreducible D.π.representation :=
    (D.ambient.packet.label D.ambient.occ).val.exists_eq.choose_spec.choose
  obtain ⟨hcompact, ⟨s, hs⟩, hnz⟩ := reorder_and_split M C Q B hR hπ
  obtain ⟨q, hq, _⟩ := D.head
  have ht : T.IsSubquotient (J.obj D.π) :=
    adjoint_subquotient adj hT hπ (q.comp e.toIntertwiningMap)
      (hq.comp e.toLinearEquiv.surjective)
  have hsub : D.π.IsSubquotient M.smoothTop :=
    SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom (q.comp s), hq.comp hs.surjective⟩
  have hlen : M.smoothTop.HasFiniteLength := by
    obtain ⟨n, t, _, ht, _⟩ := hmatch
    exact LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength
      (A := M.smoothTop.obj) (n := n) ⟨t, ht⟩
  have hcount := (SmoothRep.multiplicity_one_of_exactImage J
    (jacquetFunctor_mapsShortExactIntertwiners op hB hcompact) hlen hπ hsub hT ht
    (jacquet_count hT hpieces)).1
  obtain ⟨hstd, hcompl⟩ := split_count (A := Rep.of D.std.act) (P := M.smoothTop.obj)
    (T := D.π.obj) M.into s hs q hq hπ hcount
  exact ⟨largest D hstd, hnz, hstd, hcompl, transfer hmatch⟩

end Langlands.Endoscopy.CoTempered
