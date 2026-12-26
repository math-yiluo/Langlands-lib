import Langlands.Endoscopy.Archimedean.InducedTypes
import Langlands.Endoscopy.Archimedean.TraceOccurrenceProof
import Langlands.Representation.RealReductive.VoganUnitaryShift
import Langlands.Representation.RealReductive.LanglandsClassification.NormalizedInductionCompactUnitary
import Langlands.Representation.Unitary.CompactGroupFiniteType

/-! # Detection and interpolation for normalized inducing blocks -/

noncomputable section
open MeasureTheory Langlands.RealReductive
open scoped Classical Matrix

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v w a b r t p

namespace TypeLength

variable {A : Tests.{u,v}} (L : TypeLength A) {I : Type*}

private theorem transport {C : CompactModel A} {τ σ : A.Types}
    (he : Nonempty (σ.rep.Equiv τ.rep)) (ho : Occurs (A := A) τ C.action) :
    Occurs (A := A) σ C.action := by
  obtain ⟨e⟩ := he
  obtain ⟨i, hi⟩ := ho
  exact ⟨i.comp e.toIntertwiningMap, hi.comp e.toLinearEquiv.injective⟩

theorem exists_lowest (C : CompactModel A)
    (h : ∃ τ, Occurs (A := A) τ C.action) : ∃ τ, τ ∈ L.lowest C := by
  obtain ⟨τ, hτ⟩ := h
  obtain ⟨s, hs⟩ := L.proper (L.size τ)
  let S := s.filter fun σ => Occurs (A := A) σ C.action
  obtain ⟨σ, hσ, e⟩ := hs τ le_rfl
  have hσ' : σ ∈ S := Finset.mem_filter.mpr ⟨hσ, transport e hτ⟩
  obtain ⟨ρ, hρ, hmin⟩ := Finset.exists_min_image S L.size ⟨σ, hσ'⟩
  refine ⟨ρ, (Finset.mem_filter.mp hρ).2, fun κ hκ => ?_⟩
  rcases le_total (L.size κ) (L.size τ) with hle | hle
  · obtain ⟨π, hπ, he⟩ := hs κ hle
    exact (hmin π (Finset.mem_filter.mpr ⟨hπ, transport he hκ⟩)).trans_eq (L.congr π κ he)
  · exact ((hmin σ hσ').trans_eq (L.congr σ τ e)).trans hle

variable {C : I → CompactModel.{u,v,r} A} {m : I → A.Types}

theorem finite_below (hsep : L.Separates C) (hm : ∀ i, m i ∈ L.lowest (C i))
    (b : ℝ) : {i | L.size (m i) ≤ b}.Finite := by
  obtain ⟨s, hs⟩ := L.proper b
  have hf (σ : A.Types) : {i | σ ∈ L.lowest (C i)}.Finite := by
    apply Set.Subsingleton.finite
    exact fun i hi j hj => hsep i j σ hi hj
  refine (s.finite_toSet.biUnion (fun σ _ => hf σ)).subset ?_
  intro i hi
  obtain ⟨σ, hσ, he⟩ := hs (m i) hi
  refine Set.mem_biUnion hσ ?_
  exact ⟨transport he (hm i).1, fun τ ht => (L.congr σ (m i) he).trans_le ((hm i).2 τ ht)⟩

private abbrev byMinimum (d : I → ℝ) : PartialOrder I where
  le i j := i = j ∨ d i < d j
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro i j k (rfl | hij) hjk
    · exact hjk
    rcases hjk with rfl | hjk
    · exact Or.inr hij
    exact Or.inr (lt_trans hij hjk)
  le_antisymm := by
    rintro i j (h | h) (h' | h')
    · exact h
    · exact h
    · exact h'.symm
    · exact (lt_asymm h h').elim

private theorem representatives (Ω : Set A.Types) (b : ℝ)
    (hb : ∀ τ ∈ Ω, L.size τ ≤ b)
    (hc : ∀ τ ∈ Ω, ∀ σ : A.Types, Nonempty (σ.rep.Equiv τ.rep) → σ ∈ Ω) :
    ∃ s : Finset A.Types, (∀ τ ∈ s, τ ∈ Ω) ∧
      ∀ ρ : Representation ℂ A.K (A.X → ℂ), typeSum ρ Ω ≤ typeSum ρ ↑s := by
  obtain ⟨s, hs⟩ := L.proper b
  refine ⟨s.filter (· ∈ Ω), fun _ h => (Finset.mem_filter.mp h).2, fun ρ => ?_⟩
  refine typeSum_le fun τ hτ F x => ?_
  obtain ⟨σ, hσ, he⟩ := hs τ (hb τ hτ)
  have h : σ ∈ s.filter (· ∈ Ω) := Finset.mem_filter.mpr ⟨hσ, hc τ hτ σ he⟩
  obtain ⟨e⟩ := he
  obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
  exact mem_typeSum (τ := σ) h (F.comp e.toIntertwiningMap) y

theorem interpolation {D : Spectrum A.test} {C : D.Label → CompactModel A}
    (hsep : L.Separates C) (m : D.Label → A.Types) (hm : ∀ i, m i ∈ L.lowest (C i))
    (O : A.Types → Finset D.Label)
    (hO : ∀ τ i, i ∈ O τ ↔ Occurs (A := A) τ (C i).action)
    (hdet : ∀ Ω (f : A.test), f.val ∈ A.leftPart Ω → ∀ y, D.transform f y ≠ 0 →
      ∃ τ ∈ Ω, D.label y ∈ O τ)
    (hlift : L.SingleBlock D C) :
    ∃ o : PartialOrder D.Label, Nonempty (@Interpolation A D o) := by
  choose b hb using hlift
  have hr (i : D.Label) := L.representatives {τ | L.size τ ≤ b i} (b i)
    (fun _ h => h) (fun τ h σ e => (L.congr σ τ e).trans_le h)
  have hl (i : D.Label) := L.representatives (L.lowest (C i)) (L.size (m i))
    (fun _ h => h.2 _ (hm i).1) (fun τ h σ e =>
      ⟨transport e h.1, fun π hπ => (L.congr σ τ e).trans_le (h.2 π hπ)⟩)
  choose left hleft using hl
  choose right hright using hr
  let o := byMinimum fun i => L.size (m i)
  refine ⟨o, ⟨⟨?_, O, hdet, left, right, ?_, ?_⟩⟩⟩
  · intro i
    refine (L.finite_below hsep hm (L.size (m i))).subset ?_
    intro j hj
    change j = i ∨ L.size (m j) < L.size (m i) at hj
    change L.size (m j) ≤ L.size (m i)
    exact hj.elim (fun h => h ▸ le_rfl) le_of_lt
  · intro i τ hτ j hj
    have hi := (hleft i).1 τ hτ
    have ho := (hO τ j).mp hj
    have hle := (hm j).2 τ ho
    rcases hle.eq_or_lt with he | ht
    · exact Or.inl (hsep j i τ ⟨ho, fun σ hσ => he ▸ (hm j).2 σ hσ⟩ hi)
    · exact Or.inr (ht.trans_le (hi.2 _ (hm i).1))
  · intro i f
    obtain ⟨g, hg, hg', he⟩ := hb i f
    exact ⟨g, (hleft i).2 A.left hg, (hright i).2 A.right hg', he⟩

end TypeLength

section Models

private theorem exists_compact_type (A : Tests) (π : HilbertRepresentation A.G)
    [Nontrivial π.Space] (hu : ∀ k : A.K, ∀ x y,
      inner ℂ (π.action k.val x) (π.action k.val y) = inner ℂ x y) :
    ∃ τ : A.Types, Occurs (A := A) τ
      (π.toFrechet.linearRepresentation.comp A.K.subtype) := by
  let ρ := π.action.comp A.K.subtype
  have : CompactSpace A.K := isCompact_iff_compactSpace.mp A.compact
  have hc (x : π.Space) : Continuous fun k => ρ k x :=
    π.continuous_action.comp (continuous_subtype_val.prodMk (continuous_const (y := x)))
  obtain ⟨d, σ, hσ, _, hir, T, hT, hne⟩ :=
    CompactUnitary.exists_irreducible_intertwiner ρ hu hc ⊤ (by simpa using
      (isCompact_univ : IsCompact (Set.univ : Set A.K)))
  let j : A.K →* (⊤ : Subgroup A.K) :=
    ⟨⟨fun k => ⟨k, Subgroup.mem_top k⟩, rfl⟩, fun _ _ => rfl⟩
  let τ := KFiniteDual.matrixRep (σ.comp j)
  have hτ (x : Fin d → ℂ) : Continuous fun k => τ k x :=
    (hσ.comp (show Continuous j from continuous_id.subtype_mk _)).matrix_mulVec continuous_const
  have hn : Nontrivial (Fin d → ℂ) := by
    by_contra! h
    exact hne (LinearMap.ext fun x => (congrArg T (Subsingleton.elim x 0)).trans (map_zero T))
  have hi : τ.IsIrreducible := by
    have : Nontrivial (Subrepresentation τ) :=
      ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ (Fin d → ℂ))
        (congrArg Subrepresentation.toSubmodule h)⟩
    refine ⟨fun S => ?_⟩
    rcases hir S.toSubmodule (fun k x hx => S.apply_mem_toSubmodule k.val hx) with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective h)
    · exact Or.inr (Subrepresentation.toSubmodule_injective h)
  let F : τ.IntertwiningMap (π.toFrechet.linearRepresentation.comp A.K.subtype) :=
    { toLinearMap := T
      isIntertwining' := fun k => LinearMap.ext (hT (j k)) }
  refine ⟨⟨d, τ, hτ, hi⟩, F, ?_⟩
  exact (Representation.IsIrreducible.injective_or_eq_zero F).resolve_right
    (fun h => hne (congrArg Representation.IntertwiningMap.toLinearMap h))

variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {R : RealReductiveGroup 𝔸 G} (M : InducingBlock.{u,w,p} R)
  {X : Type v} [TopologicalSpace X] {B : TwistedSpace G X} (hB : B.IsTopological) (δ : X)

theorem InducingBlock.some_type :
    ∃ τ, Occurs (A := Tests.smooth R B hB δ) τ (M.model hB δ 0).action := by
  have := M.nonzero
  have := M.P.nontrivial_normalizedInduction M.σ 0
  exact exists_compact_type (Tests.smooth R B hB δ) (M.P.normalizedInduction M.σ 0)
    (normalizedInductionCompactUnitary (R := R) M.P M.σ 0)

theorem InducingBlock.change (ν η : M.P.ComplexDual) :
    ∃ F : (M.model hB δ ν).action.IntertwiningMap (M.model hB δ η).action,
      Function.Injective F := by
  let e := M.P.compactParameterChange M.σ ν η
  exact ⟨{ toLinearMap := e.toLinearEquiv.toLinearMap
           isIntertwining' := fun k => LinearMap.ext
             (M.P.compactParameterChange_action M.σ ν η k) }, e.injective⟩

end Models

theorem inducedTypes : InducedTypesStatement.{u,v,w,a,b,t,p} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ meas borel R X _ B hB δ μ hμ ω A D M L C hsep hexp
  have hmin (i : D.Label) : ∃ τ, τ ∈ L.lowest (C i) :=
    L.exists_lowest (C i) ((M i).some_type hB δ)
  choose m hm using hmin
  have hfin (τ : A.Types) : {i | Occurs (A := A) τ (C i).action}.Finite :=
    (L.finite_below hsep hm (L.size τ)).subset fun i hi => (hm i).2 τ hi
  have change (i : D.Label) (ν : (M i).P.ComplexDual) :=
    (M i).change hB δ ν 0
  refine ⟨fun τ => (hfin τ).subset ?_, ?_⟩
  · rintro i ⟨ν, J, hJ⟩
    obtain ⟨F, hF⟩ := change i ν
    exact ⟨F.comp J, hF.comp hJ⟩
  · have hspan (y : D.Point) : (fun f => D.transform f y) ∈ Submodule.span ℂ
        {f | @IsTraceOf.{u,v,t,max u w} A meas borel δ μ ω (C (D.label y)) f} := by
      refine Submodule.span_mono ?_ (hexp y)
      rintro f ⟨ν, π, J, hJ, ht⟩
      obtain ⟨F, hF⟩ := change (D.label y) ν
      exact ⟨π, F.comp J, hF.comp hJ, ht⟩
    obtain ⟨O, hO, hdet, hbound⟩ :=
      (@traceOccurrence A meas borel δ μ hμ ω).2.2 D C hspan hfin
    exact ⟨hbound, L.interpolation hsep m hm O hO hdet⟩

end Langlands.Endoscopy.Archimedean.CompactTransfer
