import Langlands.BaseChange.Unitary.SimilitudeAdelicCentralizerComparison
import Langlands.BaseChange.Unitary.SimilitudeFibreCentralizerComparisonProof
import Langlands.BaseChange.Unitary.SimilitudeInfiniteConjugacyProof
import Langlands.BaseChange.Unitary.SimilitudePositiveCentreNormProof
import Langlands.Global.AdelicOpenIwasawaCompact
import Langlands.Global.AdelicGroupProductNaturality

/-! # Topological and rational compatibility of the centralizer comparison -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 3500
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types true
set_option backward.isDefEq.respectTransparency true

open AlgebraicGeometry CategoryTheory NumberField Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj NNReal TensorProduct NumberField

namespace Langlands.BaseChange.Unitary
namespace AdelicCentralizer

private theorem continuous_of_closed_graph {X Y : Type} [Group X] [Group Y]
    [TopologicalSpace X] [TopologicalSpace Y] [IsTopologicalGroup X] [IsTopologicalGroup Y]
    [LocallyCompactSpace X] [T2Space X] [SigmaCompactSpace X] [SigmaCompactSpace Y]
    (f : X →* Y) (h : IsClosed (f.graph : Set (X × Y))) : Continuous f := by
  let : SigmaCompactSpace f.graph := h.sigmaCompactSpace
  let p := (MonoidHom.fst X Y).comp f.graph.subtype
  have hp : Continuous p := continuous_fst.comp continuous_subtype_val
  have hs : Function.Surjective p := fun x => ⟨⟨(x, f x), by rw [MonoidHom.mem_graph]⟩, rfl⟩
  apply ((p.isOpenMap_of_sigmaCompact hs hp).isQuotientMap hp hs).continuous_iff.mpr
  have he : f ∘ p = fun z : f.graph => z.val.2 := by
    funext z
    exact (MonoidHom.mem_graph.mp z.property)
  rw [he]
  exact continuous_snd.comp continuous_subtype_val

section Separation

variable {k : Type} [Field k] [NumberField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]

local notation "A" => Adeles k
local notation "Y" => AdelicGroupPoints k H
local notation "m[" T ", " f "]" => GroupScheme.affinePointMap T (CommAlgCat.ofHom f)

/-- Coefficient extensions on which the two elements become conjugate
separate points of every affine group. -/
private def Separates (a b : Y) : Prop :=
  ∀ (T : GroupScheme (Spec (CommRingCat.of k))) [IsAffine T.X.left]
    (x y : AdelicGroupPoints k T),
    (∀ {S : Type} [CommRing S] [Algebra k S] [TopologicalSpace S] [IsTopologicalRing S]
      [T2Space S] (f : A →ₐ[k] S), Continuous f →
      ∀ c : H.affinePoints (CommAlgCat.of k S), c⁻¹ * m[H, f] a * c = m[H, f] b →
        m[T, f] x = m[T, f] y) → x = y

attribute [local instance] finitePlaceClosureNorm

private theorem separates_of_local (a b : Y)
    (hi : ∃ c : InfiniteAdelicGroupPoints k H,
      c⁻¹ * infinite k H a * c = infinite k H b)
    (hf : ∀ v : Langlands.Global.FinitePlace k, SimilitudeStablyConjugate (k := k)
      (F := FiniteCompletion k v) (G := H) (atPlace k H (.inr v) a) (atPlace k H (.inr v) b)) :
    Separates (H := H) a b := by
  intro T _ x y h
  apply ext_atPlace k T
  rintro (v | v)
  · obtain ⟨c, hc⟩ := hi
    have he : infinite k T x = infinite k T y :=
      h (AlgHom.fst k (InfiniteAdeleRing k) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)) continuous_fst c hc
    change atInfinitePlace k T v x = atInfinitePlace k T v y
    rw [atInfinitePlace_eq_atPlace_infinite, atInfinitePlace_eq_atPlace_infinite, he]
  · let F := FiniteCompletion k v
    let e := (Algebra.ofId F (AlgebraicClosure F)).restrictScalars k
    let f := adeleProjection k (.inr v)
    have he : Continuous e := (inducing_algebraMap_finitePlaceClosure v).continuous
    have comp (U : GroupScheme (Spec (CommRingCat.of k))) (z : AdelicGroupPoints k U) :
        m[U, e.comp f] z = m[U, e] (atPlace k U (.inr v) z) :=
      DFunLike.congr_fun (U.affinePointMap_comp (CommAlgCat.ofHom f) (CommAlgCat.ofHom e)) z
    obtain ⟨c, -, hc⟩ := hf v
    have hz := h (e.comp f) (he.comp (continuous_adeleProjection k (.inr v))) c (by
      rw [comp, comp]
      exact hc)
    rw [comp, comp] at hz
    apply T.affinePointEvaluation_injective
    funext r
    apply e.injective
    exact (T.affinePointEvaluation_map (CommAlgCat.ofHom e) _ r).symm.trans
      ((congrArg (fun z => T.affinePointEvaluation _ z r) hz).trans
        (T.affinePointEvaluation_map (CommAlgCat.ofHom e) _ r))

private def Matches (a b x y : Y) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra k S] [TopologicalSpace S] [IsTopologicalRing S]
    [T2Space S] (f : A →ₐ[k] S), Continuous f →
    ∀ c : H.affinePoints (CommAlgCat.of k S), c⁻¹ * m[H, f] a * c = m[H, f] b →
      c⁻¹ * m[H, f] x * c = m[H, f] y

private theorem Matches.unique {a b x y z : Y} (hs : Separates (H := H) a b)
    (hy : Matches (H := H) a b x y) (hz : Matches (H := H) a b x z) : y = z := by
  apply hs H
  intro S _ _ _ _ _ f hf c hc
  exact (hy f hf c hc).symm.trans (hz f hf c hc)

omit [IsAffine H.X.left] in
private theorem Matches.norm {a b x y : Y} (hs : Separates (H := H) a b)
    (hy : Matches (H := H) a b x y) :
    x ∈ normOneSubgroup k H ↔ y ∈ normOneSubgroup k H := by
  rw [mem_normOneSubgroup, mem_normOneSubgroup]
  apply forall_congr'
  intro χ
  let T := Gm (Spec (CommRingCat.of k))
  have he : AdelicGroupPoints.map k H T.toGrp χ x = AdelicGroupPoints.map k H T.toGrp χ y := by
    apply hs T.toGrp
    intro S _ _ _ _ _ f hf c hc
    have hn (z : Y) : m[T.toGrp, f] (AdelicGroupPoints.map k H T.toGrp χ z) =
        H.affinePointsTarget χ (CommAlgCat.of k S) (m[H, f] z) :=
      DFunLike.congr_fun (H.affinePointsTarget_naturality χ (CommAlgCat.ofHom f)) z
    rw [hn, hn, ← hy f hf c hc]
    apply (Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k S)).injective
    change characterUnits k H χ (CommAlgCat.of k S) _ = characterUnits k H χ (CommAlgCat.of k S) _
    rw [map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul]
  have hn := congrArg (fun z => IdeleAbsoluteValue.full k
    (Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k A) z)) he
  exact iff_of_eq (congrArg (· = 1) hn)

private theorem Matches.closed {Z : Type} [TopologicalSpace Z] {a b : Y}
    {x y : Z → Y} (hx : Continuous x) (hy : Continuous y) :
    IsClosed {z | Matches (H := H) a b (x z) (y z)} := by
  unfold Matches
  simp only [Set.ofPred_forall]
  repeat' refine isClosed_iInter fun _ => ?_
  rename_i S _ _ _ _ _ f hf c hc
  let : TopologicalSpace (H.affinePoints (CommAlgCat.of k S)) :=
    H.affinePointsTopologicalSpace (CommAlgCat.of k S)
  have : T2Space (H.affinePoints (CommAlgCat.of k S)) := H.affinePointsT2Space _
  have : IsTopologicalGroup (H.affinePoints (CommAlgCat.of k S)) := H.affinePointsIsTopologicalGroup _
  have hm : Continuous m[H, f] := H.continuous_affinePointMap (CommAlgCat.ofHom f) hf
  exact isClosed_eq ((continuous_const.mul (hm.comp hx)).mul continuous_const) (hm.comp hy)

local notation "X" => AdelicGroupPoints k G
local notation "P" => RationalGroupPoints k G
local notation "Q" => RationalGroupPoints k H
local notation "r" => rational k G
local notation "t" => rational k H
local notation "C[" z "]" => twistedCentralizer (MonoidHom.id _) z

private theorem rational_iff (j : X →* Y) (θ : Y →* Y) (l : ℕ) (g : P) (y : Q)
    (jk : P →* Q) (θk : Q →* Q)
    (hj : ∀ a, t (jk a) = j (r a)) (hθ : ∀ a, t (θk a) = θ (t a))
    (hs : Separates (H := H) (j (r g)) (similitudeOrderedNorm θ l (t y)))
    (hk : HasSimilitudeCentralizerComparison (k := k) (H := H) (R := k) jk θk l g y)
    (e : C[r g] ≃* twistedCentralizer θ (t y))
    (he : ∀ p : C[r g], Matches (H := H) (j (r g)) (similitudeOrderedNorm θ l (t y))
      (j p.val) (e p).val) (p : C[r g]) :
    p.val ∈ rationalSubgroup k G ↔ (e p).val ∈ rationalSubgroup k H := by
  obtain ⟨ek, hek⟩ := hk
  have square (u : C[g]) (v : C[r g]) (hu : r u.val = v.val) : t (ek u).val = (e v).val := by
    refine Matches.unique hs ?_ (he v)
    intro S _ _ _ _ _ f _ c hc
    let F := f.comp (Algebra.ofId k A)
    have comp (q : Q) : m[H, F] q = m[H, f] (t q) :=
      DFunLike.congr_fun (H.affinePointMap_comp (CommAlgCat.ofHom (Algebra.ofId k A))
        (CommAlgCat.ofHom f)) q
    have hc' : c⁻¹ * m[H, F] (jk g) * c = m[H, F] (similitudeOrderedNorm θk l y) := by
      rw [comp, comp, hj, similitudeOrderedNorm_map _ hθ]
      exact hc
    have hz := hek F c hc' u
    change c⁻¹ * m[H, F] (jk u.val) * c = m[H, F] (ek u).val at hz
    rw [comp, comp, hj, hu] at hz
    exact hz
  constructor
  · rintro ⟨u, hu⟩
    have h : u ∈ C[g] := by
      rw [mem_twistedCentralizer, MonoidHom.id_apply]
      apply rational_injective k G
      rw [map_mul, map_mul, map_inv, hu]
      exact p.property
    exact ⟨(ek ⟨u, h⟩).val, square ⟨u, h⟩ p hu⟩
  · rintro ⟨v, hv⟩
    have h : v ∈ twistedCentralizer θk y := by
      rw [mem_twistedCentralizer]
      apply rational_injective k H
      rw [map_mul, map_mul, map_inv, hθ, hv]
      exact (e p).property
    obtain ⟨u, hu⟩ := ek.surjective ⟨v, h⟩
    have h' : r u.val ∈ C[r g] := by
      have hm : u.val⁻¹ * g * u.val = g := u.property
      rw [mem_twistedCentralizer, MonoidHom.id_apply, ← map_inv, ← map_mul, ← map_mul, hm]
    let q : C[r g] := ⟨r u.val, h'⟩
    have hq : q = p := by
      apply e.injective
      apply Subtype.ext
      rw [← square u q rfl, hu]
      exact hv
    exact ⟨u.val, congrArg Subtype.val hq⟩

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

private theorem upgrade (j : X →* Y) (θ : Y →* Y) (l : ℕ) (g : P) (y : Y)
    (jk : P →* Q) (θk : Q →* Q)
    (hj : ∀ a, t (jk a) = j (r a)) (hθ : ∀ a, t (θk a) = θ (t a))
    (hjc : Continuous j) (hθc : Continuous θ)
    (hn : ∀ a, a ∈ normOneSubgroup k G ↔ j a ∈ normOneSubgroup k H)
    (hs : Separates (H := H) (j (r g)) (similitudeOrderedNorm θ l y))
    (ha : HasSimilitudeCentralizerComparison (k := k) (H := H) (R := A) j θ l (r g) y)
    (hk : ∀ q : Q, t q = y → HasSimilitudeCentralizerComparison (k := k) (H := H) (R := k)
      jk θk l g q) :
    HasSimilitudeAdelicCentralizerComparison (k := k) (G := G) (H := H) j θ l g y := by
  obtain ⟨e, he⟩ := ha
  have hm (p : C[r g]) : Matches (H := H) (j (r g)) (similitudeOrderedNorm θ l y)
      (j p.val) (e p).val := fun f _ c hc => he f c hc p
  have hc := isClosed_twistedCentralizer (MonoidHom.id X) continuous_id (r g)
  have hd := isClosed_twistedCentralizer θ hθc y
  have hcl := hc.locallyCompactSpace
  have hcs := hc.sigmaCompactSpace
  have hds := hd.sigmaCompactSpace
  have := hd.locallyCompactSpace
  have hec : Continuous e := by
    apply continuous_of_closed_graph e.toMonoidHom
    have hgraph : (e.toMonoidHom.graph : Set (C[r g] × twistedCentralizer θ y)) =
        {z | Matches (H := H) (j (r g)) (similitudeOrderedNorm θ l y) (j z.1.val) z.2.val} := by
      ext z
      change e z.1 = z.2 ↔ _
      constructor
      · intro hz
        exact hz ▸ hm z.1
      · intro hz
        exact Subtype.ext (Matches.unique hs (hm z.1) hz)
    rw [hgraph]
    exact Matches.closed (hjc.comp (continuous_subtype_val.comp continuous_fst))
      (continuous_subtype_val.comp continuous_snd)
  let E := e.toEquiv.toHomeomorphOfContinuousOpen hec
    (e.toMonoidHom.isOpenMap_of_sigmaCompact e.surjective hec)
  refine ⟨{ e with continuous_toFun := hec, continuous_invFun := E.symm.continuous },
    fun p => (hn _).trans (Matches.norm hs (hm p)), ?_, he⟩
  rintro ⟨q, hq⟩
  subst y
  exact rational_iff j θ l g q jk θk hj hθ hs (hk q rfl) e hm

end Separation
end AdelicCentralizer

open AdelicCentralizer

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "J" => AdelicGroupPoints.map k G H j
local notation "θ" => adelicAut k τ

private theorem weil_norm_pow {F : Type} [Field F] [Algebra k F]
    (x : (G).affinePoints (CommAlgCat.of k F)) :
    IsSimilitudeStableNorm (k := k) (F := F) j τ l (x ^ l)
      ((G).affinePointsTarget j (CommAlgCat.of k F) x) := by
  let : IsGalois k L := D.cyclic.isGalois
  let R := CommAlgCat.of k F
  let i := (G).affinePointsTarget j R
  let T := (H).affinePointsTarget (τ).asIso.hom R
  have hf : T (i x) = i x :=
    (AffineWeil.mem_range_unit_iff_galois_fixed k L G R _).mp ⟨x, rfl⟩ D.generator
  change SimilitudeStablyConjugate (similitudeOrderedNorm T l (i x)) (i (x ^ l))
  simp only [similitudeOrderedNorm, Function.iterate_fixed hf, List.map_const', List.prod_replicate,
    List.length_range, map_pow]
  exact IsTwistedConjugate.refl _ _ _

private theorem weil_norm_iff (p : AdelicGroupPoints k G) :
    p ∈ normOneSubgroup k G ↔ J p ∈ normOneSubgroup k H := by
  refine Iff.trans ?_ ((similitudePositiveCentreNorm D).2 (p ^ l) (J p) ?_ ?_)
  · constructor
    · exact fun hp => Subgroup.pow_mem _ hp _
    · intro hp
      rw [mem_normOneSubgroup] at hp ⊢
      intro χ
      have he := hp χ
      rw [map_pow] at he
      apply Units.ext
      exact (pow_eq_one_iff_of_nonneg (show (0 : ℝ≥0) ≤ characterNorm k G χ p from zero_le)
        D.cyclic.pos.ne').mp (congrArg Units.val he)
  · intro v
    rw [atPlace_map, map_pow]
    exact weil_norm_pow D (F := v.Completion) _
  · intro v
    rw [atPlace_map, map_pow]
    exact weil_norm_pow D (F := FiniteCompletion k v) _

private theorem separates_norm (C : SimilitudeGlobalArchimedeanCharts D)
    (g : RationalGroupPoints k G) (y : AdelicGroupPoints k H)
    (hy : IsSimilitudeAdelicNormClass j τ l g y) :
    Separates («H» := H) (J (rational k G g)) (similitudeOrderedNorm (θ).toMonoidHom l y) := by
  apply separates_of_local
  · let R := CommAlgCat.of k (InfiniteAdeleRing k)
    let T := (H).affinePointsTarget (τ).asIso.hom R
    have hn : infinite k H (similitudeOrderedNorm (θ).toMonoidHom l y) =
        similitudeOrderedNorm T l (infinite k H y) :=
      similitudeOrderedNorm_map (infinite k H).toMonoidHom
        (T := (θ).toMonoidHom) (S := T) (fun z => infinite_map' (τ).asIso.hom z) l y
    rw [hn, infinite_map']
    exact ((similitudeInfiniteConjugacy D g).2 y hy C).elim fun c h =>
      h.elim fun _ e => ⟨c, e.1⟩
  · intro v
    let T := (H).affinePointsTarget (τ).asIso.hom (placeCompletion k (.inr v))
    have hn : atPlace k H (.inr v) (similitudeOrderedNorm (θ).toMonoidHom l y) =
        similitudeOrderedNorm T l (atPlace k H (.inr v) y) :=
      similitudeOrderedNorm_map (atPlace k H (.inr v)).toMonoidHom
        (T := (θ).toMonoidHom) (S := T) (fun z => atPlace_map k H (τ).asIso.hom (.inr v) z) l y
    rw [hn, atPlace_map]
    exact IsTwistedConjugate.symm (hy.2 v)

/-- The adelic centralizer identifications respect the topology,
the rational points for a principal target, and the norm-one subgroups. -/
theorem similitudeAdelicCentralizerComparison : SimilitudeAdelicCentralizerComparison D := by
  intro C g hg
  have h := similitudeFibreCentralizerComparison D g hg
  constructor
  · intro x hx
    refine upgrade («G» := G) («H» := G) (MonoidHom.id _) (MonoidHom.id _) 1 g x
      (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) (fun _ => rfl)
      continuous_id continuous_id (fun _ => Iff.rfl) ?_ (h.1 x hx) ?_
    · have h1 : similitudeOrderedNorm (MonoidHom.id _) 1 x = x := by
        simp [similitudeOrderedNorm]
      rw [h1]
      apply separates_of_local _ _ _ hx.2
      obtain ⟨c, hc⟩ := isConj_iff.mp ((similitudeInfiniteConjugacy D g).1 x hx)
      exact ⟨c⁻¹, by rw [inv_inv]; exact hc⟩
    · intro q hq
      exact h.2.1 q (hq.symm ▸ hx)
  · intro y hy
    refine upgrade («G» := G) («H» := H) (J).toMonoidHom (θ).toMonoidHom l g y
      ((G).affinePointsTarget j (CommAlgCat.of k k))
      ((H).affinePointsTarget (τ).asIso.hom (CommAlgCat.of k k))
      (fun a => DFunLike.congr_fun (rational_naturality k G j) a)
      (fun a => DFunLike.congr_fun (rational_naturality k H (τ).asIso.hom) a)
      (J).continuous (θ).continuous (weil_norm_iff D) (separates_norm D C g y hy)
      (h.2.2.1 y hy) ?_
    intro q hq
    exact h.2.2.2 q (hq.symm ▸ hy)

end Langlands.BaseChange.Unitary
