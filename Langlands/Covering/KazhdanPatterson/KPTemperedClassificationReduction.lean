import Langlands.Covering.KazhdanPatterson.KPUnitarySegmentHeadUnlinked
import Langlands.Covering.KazhdanPatterson.KPTemperedClassificationStatement
import Langlands.Covering.KazhdanPatterson.KPEssentiallySquareIntegrableSegmentHeadStatement
import Langlands.Covering.KazhdanPatterson.KPSquareIntegrableProductTemperedStatement
import Langlands.Covering.KazhdanPatterson.KPTemperedSquareIntegrableSummandStatement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentClassificationProof
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCosocleExchange
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductPeeling
import Langlands.Covering.KazhdanPatterson.KPMultisegmentUnlinkedReversal
import Langlands.Covering.KazhdanPatterson.KPMultisegmentWeakInvariance

/-! # Reduction of the tempered classification to square-integrable realization and induction -/

noncomputable section
namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory MeasureTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

namespace TemperedReduction

private theorem equal_of_matching {α : Type*} {k l : ℕ} (a : Fin k → α) (b : Fin l → α)
    (e : Fin k ≃ Fin l) (he : ∀ i, a i = b (e i)) :
    (List.ofFn a : Multiset α) = ↑(List.ofFn b) := by
  have h : k = l := by simpa using Fintype.card_congr e
  subst l
  rw [show a = b ∘ e from funext he]
  exact Multiset.coe_eq_coe.mpr (Equiv.Perm.ofFn_comp_perm e b)

private theorem split_iso {E A : Type} [Group E] [TopologicalSpace E] [CommGroup A]
    {ι : A →* E} {η : FaithfulCoefficientCharacter A}
    {P Q : GenuineSmoothRep.{0, 0, 0} ι η} (hP : P.obj.IsIrreducible)
    (hQ : Q.obj.IsIrreducible) (i : P ⟶ Q) (p : Q ⟶ P) (hi : i ≫ p = 𝟙 P) :
    Nonempty (Q ≅ P) := by
  let : P.obj.representation.IsIrreducible := hP
  let : Q.obj.representation.IsIrreducible := hQ
  have hleft : Function.LeftInverse (SmoothRep.hom p.hom) (SmoothRep.hom i.hom) := by
    intro x
    exact congrArg (fun f : P ⟶ P => SmoothRep.hom f.hom x) hi
  rcases Representation.IsIrreducible.bijective_or_eq_zero (SmoothRep.hom i.hom) with h | h
  · exact ⟨ObjectProperty.isoMk _ (SmoothRep.mkIso ((SmoothRep.hom i.hom).ofBijective h).symm)⟩
  · let : Nontrivial P.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ E)
      P.obj.representation.asModule
    obtain ⟨x, hx⟩ := exists_ne (0 : P.obj)
    exact absurd (hleft.injective (show SmoothRep.hom i.hom x = SmoothRep.hom i.hom 0 by rw [h]; rfl)) hx

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
set_option quotPrecheck false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{0, 0} (𝒢 s) (D s).topology ε
set_option quotPrecheck false in
local notation "Seg" => KPCuspidalSegment.{0, 0} hn hA K H c D ε
set_option quotPrecheck false in
local notation "OrdK" => KPMultisegmentOrdering.{0, 0} hn hA K H c D ε
set_option quotPrecheck false in
local notation "CharK" s:max => (Subgroup.center (𝒢 s).Extension →* ℂˣ)

private def SameFactor {s t : ℕ} (V : 𝓡 s) (W : 𝓡 t) : Prop :=
  ∃ h : s = t, letI := (D t).topology
    IsKPWeaklyEquivalent (inl (𝒢 t)) (projection (𝒢 t)) (D t).continuous_projection
      (projection_inl (𝒢 t)) n hn ε (Eq.ndrec (motive := fun k => 𝓡 k) V h) W

private def Presents {s : ℕ} (V : 𝓡 s) (Δ : Seg) : Prop :=
  Δ.val.degree = s ∧ ∃ (d : OrdK s) (ω : CharK s), d.multisegment = {Δ} ∧ d.IsLanglandsHead ω V

variable [NeZero n] (hClass : ∀ r, KPMultisegmentClassificationAtRank hn hA K H c D ε r)
  (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)

include hClass hUnique in
private theorem compare_same_rank {s : ℕ} {V W : 𝓡 s} {Δ Γ : Seg}
    (hv : Presents V Δ) (hw : Presents W Γ) :
    SameFactor (hn := hn) V W ↔ Δ.IsWeaklyEquivalent Γ := by
  obtain ⟨-, d, ω, hd, hx⟩ := hv
  obtain ⟨-, d', ω', hd', hy⟩ := hw
  have he := ((hClass s).2.2.2.2.2.2.2.1 d d' ω ω' V W hx hy).2
  have hm : d.multisegment.IsWeaklyEquivalent d'.multisegment ↔ Δ.IsWeaklyEquivalent Γ := by
    rw [KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq
        hUnique.exponent_eq_of_isBaseWeaklyEquivalent d.multisegment d'.multisegment, hd, hd',
      Multiset.map_singleton, Multiset.map_singleton, Multiset.singleton_inj,
      KPCuspidalSegment.weakLabel_eq_iff
        hUnique.exponent_eq_of_isBaseWeaklyEquivalent Δ Γ]
  exact ⟨fun ⟨_, h⟩ => hm.mp (he.mp h), fun h => ⟨rfl, he.mpr (hm.mpr h)⟩⟩

include hClass hUnique in
private theorem compare_factor {s t : ℕ} {V : 𝓡 s} {W : 𝓡 t} {Δ Γ : Seg}
    (hv : Presents V Δ) (hw : Presents W Γ) :
    SameFactor (hn := hn) V W ↔ Δ.IsWeaklyEquivalent Γ := by
  by_cases h : s = t
  · subst t
    exact compare_same_rank hClass hUnique hv hw
  · exact iff_of_false (fun ⟨e, _⟩ => h e)
      (fun he => h (hv.1.symm.trans (he.degree_eq.trans hw.1)))

include hUnique in
private theorem compare_segments {r : ℕ} (d d' : OrdK r) :
    d.multisegment.IsWeaklyEquivalent d'.multisegment ↔
      ∃ e : Fin d.length ≃ Fin d'.length, ∀ i, (d.segments i).IsWeaklyEquivalent (d'.segments (e i)) := by
  constructor
  · intro hm
    obtain ⟨d₁, hd₁, hl, hp⟩ :=
      KPMultisegmentOrdering.exists_isPositionwiseWeaklyEquivalent_of_isWeaklyEquivalent
        hUnique.exponent_eq_of_isBaseWeaklyEquivalent d d' hm
    obtain ⟨p, rfl⟩ := KPMultisegmentOrdering.exists_permute_eq_of_list_perm
      (d := d') (d' := d₁) (Multiset.coe_eq_coe.mp hd₁.symm)
    exact ⟨(finCongr hl).trans p, hp⟩
  · rintro ⟨e, he⟩
    rw [KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq
        hUnique.exponent_eq_of_isBaseWeaklyEquivalent]
    simp only [KPMultisegmentOrdering.multisegment, Multiset.map_coe, List.map_ofFn]
    exact equal_of_matching _ _ e (fun i => (KPCuspidalSegment.weakLabel_eq_iff
        hUnique.exponent_eq_of_isBaseWeaklyEquivalent _ _).mpr (he i))

private def Square {s : ℕ} (V : 𝓡 s) : Prop :=
  letI := (D s).topology
  letI := (D s).isTopologicalGroup
  let Q := (𝒢 s).Extension ⧸ Subgroup.center (𝒢 s).Extension
  letI : MeasurableSpace Q := borel Q
  letI : BorelSpace Q := ⟨rfl⟩
  V.obj.IsIrreducible ∧ ∀ (μ : Measure Q) [μ.IsHaarMeasure], V.obj.IsSquareIntegrableModuloCenter μ

omit [NeZero n] in
private theorem unitary {s : ℕ} (V : 𝓡 s) (hv : Square V) :
    letI := (D s).topology
    Nonempty (UnitaryCentralCharacter V.obj.representation) := by
  let := (D s).topology
  let := (D s).isTopologicalGroup
  let : LocallyCompactSpace (𝒢 s).Extension := (D s).locallyCompactSpace
  let : T2Space (𝒢 s).Extension := (D s).t2Space
  let Q := (𝒢 s).Extension ⧸ Subgroup.center (𝒢 s).Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  obtain ⟨χ, -⟩ := hv.2 (Measure.haar : Measure Q)
  exact ⟨χ⟩

private def HasHead {s : ℕ} (V : 𝓡 s) (Δ : Seg) : Prop :=
  ∃ (h : s = Δ.val.degree) (ω : CharK Δ.val.degree), IsKPSegmentHead hn hA K H c D ε Δ.val ω
    (Eq.ndrec (motive := fun k => 𝓡 k) V h)

omit [NeZero n] in
private theorem head_of_class {s : ℕ} (V : 𝓡 s) (Δ : Seg) (ω : CharK Δ.val.degree)
    (L : 𝓡 Δ.val.degree) (hL : IsKPSegmentHead hn hA K H c D ε Δ.val ω L)
    (he : (⟨Δ.val.degree, (letI := (D Δ.val.degree).topology; L.obj.isoClass)⟩ :
      Σ k : ℕ, letI := (D k).topology; SmoothRep.IsoClass.{0, 0, 0} ℂ (𝒢 k).Extension) =
        ⟨s, (letI := (D s).topology; V.obj.isoClass)⟩) : HasHead V Δ := by
  have hs : Δ.val.degree = s := (Sigma.mk.inj_iff.mp he).1
  subst s
  let := (D Δ.val.degree).topology
  obtain ⟨e⟩ := (SmoothRep.isoClass_eq_iff L.obj V.obj).mp (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  obtain ⟨m, τ, hτ, hh⟩ := hL
  exact ⟨rfl, ω, m, τ, hτ, hh.of_targetEquiv (SmoothRep.equivOfIso e)⟩

private def Realized {r : ℕ} (B : BlockShape r) (π : ∀ i, 𝓡 (B.size i)) (ω : CharK r)
    (P : 𝓡 r) (d : OrdK r) : Prop :=
  d.IsLanglandsHead ω P ∧ ∃ e : Fin B.length ≃ Fin d.length,
    ∀ i, Presents (π i) (d.segments (e i))

include hUnique in
private theorem realize
  (hPres : ∀ (Δ : Seg) (ω : CharK Δ.val.degree) (V : 𝓡 Δ.val.degree),
    IsKPSegmentHead hn hA K H c D ε Δ.val ω V → Presents V Δ)
  (hIrr : ∀ (r : ℕ) (d : OrdK r), d.IsPairwiseWeaklyUnlinked →
    ∀ (ω : CharK r) (P : 𝓡 r), d.IsCosocleProduct ω P →
      letI := (D r).topology; P.obj.IsIrreducible)
    {r : ℕ} {B : BlockShape r} {hB : 0 < B.length}
    {π : ∀ i, 𝓡 (B.size i)} {ω : CharK r} {P : 𝓡 r}
    (hπ : ∀ i, Square (π i)) (hp : IsKPInducedProduct hn hA K H c D ε B hB π ω P)
    (hh : ∀ i, ∃ Δ : Seg, HasHead (π i) Δ) :
    letI := (D r).topology
    P.obj.IsIrreducible ∧ ∃ d : OrdK r, Realized B π ω P d := by
  let := (D r).topology
  obtain ⟨k, size, pos, total⟩ := B
  change ∀ i : Fin k, ∃ Δ : Seg, HasHead (π i) Δ at hh
  choose Δ hΔ using hh
  have hs : size = fun i => (Δ i).val.degree := funext fun i => (hΔ i).choose
  subst size
  let d : OrdK r := ⟨k, Δ, total⟩
  have hhead : ∀ i : Fin k, ∃ χ : CharK (Δ i).val.degree,
      IsKPSegmentHead hn hA K H c D ε (Δ i).val χ (π i) := fun i => (hΔ i).choose_spec
  choose χ hx using hhead
  have hu : d.IsPairwiseWeaklyUnlinked := fun i j _ =>
    KPCuspidalSegment.not_isWeaklyLinked_of_unitaryHeads hUnique (Δ i) (Δ j)
      (hx i) (unitary (π i) (hπ i)) (hx j) (unitary (π j) (hπ j))
  have hcos : d.IsCosocleProduct ω P := by
    obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hp
    exact Or.inl ⟨hB, π, fun i => ⟨χ i, hx i⟩, m, τ, hτ, ⟨e.symm⟩⟩
  have hi := hIrr r d hu ω P hcos
  exact ⟨hi, d, ⟨hu.isPrecedenceOrdered, P, hcos, Classification.isIrreducibleHead_self _ hi⟩,
    Equiv.refl _, fun i => hPres (Δ i) (χ i) (π i) (hx i)⟩

include hClass hUnique in
private theorem compare_products {r : ℕ} {B B' : BlockShape r}
    {π : ∀ i, 𝓡 (B.size i)} {π' : ∀ i, 𝓡 (B'.size i)} {ω ω' : CharK r}
    {P P' : 𝓡 r} {d d' : OrdK r} (h : Realized B π ω P d) (h' : Realized B' π' ω' P' d') :
    Nonempty (P ≅ P') ↔ ω = ω' ∧ ∃ e : Fin B.length ≃ Fin B'.length,
      ∀ i, SameFactor (hn := hn) (π i) (π' (e i)) := by
  obtain ⟨hx, f, hf⟩ := h
  obtain ⟨hy, g, hg⟩ := h'
  have he := ((hClass r).2.2.2.2.2.2.2.1 d d' ω ω' P P' hx hy).1
  refine he.trans (and_comm.trans (and_congr_right fun _ => ?_))
  rw [compare_segments hUnique]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨f.trans (e.trans g.symm), fun i => ?_⟩
    apply (compare_factor hClass hUnique (hf i) (hg (g.symm (e (f i))))).mpr
    rw [g.apply_symm_apply]
    exact he (f i)
  · rintro ⟨e, he⟩
    refine ⟨f.symm.trans (e.trans g), fun j => ?_⟩
    have hj := (compare_factor hClass hUnique (hf (f.symm j)) (hg (e (f.symm j)))).mp
      (he (f.symm j))
    rw [f.apply_symm_apply] at hj
    exact hj

end TemperedReduction

open TemperedReduction

set_option maxHeartbeats 800000 in
/-- The multisegment classification and irreducibility for weakly unlinked products give
Zou's tempered classification from segment realization, tempered induction and the existence
of a square-integrable induction containing each tempered irreducible as a summand. -/
theorem kpTemperedClassification_of_squareIntegrableData
    (hAseg : KPEssentiallySquareIntegrableSegmentHeadStatement)
    (hInd : KPSquareIntegrableProductTemperedStatement)
    (hSummand : KPTemperedSquareIntegrableSummandStatement) : KPTemperedClassificationStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε SI Temp Match
  have hUnique : KPReducibilityExponentUnique hn hA K H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  have hClass := (kpMultisegmentClassification F n hζ hn hA H hH c hc ψ hψ D ε).2
  have hIrr := kpUnlinkedProductIrreducibility F n hζ hn hA H hH c hc ψ hψ D ε
  have hPres : ∀ (Δ : KPCuspidalSegment.{0, 0} hn hA K H c D ε)
      (ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ)
      (V : KPGenuineSmoothRep.{0, 0} (G Δ.val.degree) (D Δ.val.degree).topology ε),
      IsKPSegmentHead hn hA K H c D ε Δ.val ω V → Presents V Δ := by
    intro Δ ω V hv
    let d := KPMultisegmentOrdering.singleton H hn hA c hc ψ D ε Δ
    have hcos := KPMultisegmentOrdering.singleton_isCosocleProduct_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε kpOneBlockProduct Δ ω V hv
    have hu : d.IsPairwiseWeaklyUnlinked := by
      intro i j hij
      exact (hij (Subsingleton.elim (α := Fin 1) i j)).elim
    have hi := hIrr _ d hu ω V (Or.inr hcos)
    exact ⟨rfl, d, ω, rfl, hu.isPrecedenceOrdered, V, hcos, Classification.isIrreducibleHead_self _ hi⟩
  have hR : ∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
      (π : ∀ i, KPGenuineSmoothRep.{0, 0} (G (B.size i)) (D (B.size i)).topology ε)
      (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (P : KPGenuineSmoothRep.{0, 0} (G r) (D r).topology ε),
      (∀ i, SI (B.size i) (π i)) → IsKPInducedProduct hn hA K H c D ε B hB π ω P →
      letI := (D r).topology
      P.obj.IsIrreducible ∧ ∃ d : KPMultisegmentOrdering.{0, 0} hn hA K H c D ε r,
        Realized B π ω P d := by
    intro r B hB π ω P hπ hp
    refine realize hUnique hPres (fun s d hu χ V hv => hIrr s d hu χ V (Or.inr hv)) hπ hp ?_
    intro i
    let := (D (B.size i)).topology
    let := (D (B.size i)).isTopologicalGroup
    let Q := (G (B.size i)).Extension ⧸ Subgroup.center (G (B.size i)).Extension
    let : MeasurableSpace Q := borel Q
    let : BorelSpace Q := ⟨rfl⟩
    obtain ⟨Δ, χ, L, hL, he⟩ := hAseg F n hζ hn hA H hH c hc ψ hψ D ε _ (B.positive i) (π i)
      ⟨(hπ i).1, fun μ _ => ((hπ i).2 μ).isEssentiallySquareIntegrableModuloCenter⟩
    exact ⟨Δ, head_of_class (π i) Δ χ L hL he⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r B hB π ω P hπ hp
    exact ⟨(hR r B hB π ω P hπ hp).1, hInd F n hζ hn hA H hH c hc ψ hψ D ε r B hB π ω P hπ hp⟩
  · intro r hr P hP
    let := (D r).topology
    obtain ⟨B, hB, π, ω, m, τ, hπ, hτ, i, p, hip⟩ :=
      hSummand F n hζ hn hA H hH c hc ψ hψ D ε r hr P hP
    have hp : IsKPInducedProduct hn hA K H c D ε B hB π ω
        ((kpNormalizedInduction (G r) (D r) hn ε B).obj τ) := ⟨m, τ, hτ, ⟨Iso.refl _⟩⟩
    have hi := (hR r B hB π ω _ hπ hp).1
    obtain ⟨e⟩ := split_iso hP.1 hi i p hip
    exact ⟨B, hB, π, ω, hπ, hp.of_iso e⟩
  · intro r B B' hB hB' π π' ω ω' P P' hπ hπ' hp hp'
    obtain ⟨d, hd⟩ := (hR r B hB π ω P hπ hp).2
    obtain ⟨d', hd'⟩ := (hR r B' hB' π' ω' P' hπ' hp').2
    exact compare_products hClass hUnique hd hd'

end Langlands.KazhdanPatterson
