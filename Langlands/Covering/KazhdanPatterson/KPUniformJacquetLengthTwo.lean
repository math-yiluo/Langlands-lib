import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.KPUniformJacquetDetection
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.Classification.ArtinianSocleEmbedding

/-! # A length-two criterion using a detecting uniform Jacquet functor -/

noncomputable section

namespace Langlands

open _root_.CategoryTheory

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]

/-- Suppose an exact functor detects all nonzero subquotients of a finite-length
representation. An irreducible socle and a proper irreducible quotient exhaust the length
when their image lengths account for the length of the image of the whole representation. -/
theorem Classification.IsIrreducibleSocle.repLength_eq_two_of_exactFunctor_length_bound
    (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J)
    {P S W : SmoothRep.{0, uG, uV} ℂ G}
    (hS : IsIrreducibleSocle P.representation S.representation)
    (hP : P.HasFiniteLength) (hW : W.IsIrreducible)
    (q : P ⟶ W) (hq : Function.Surjective (SmoothRep.hom q))
    (hdet : ∀ X : SmoothRep.{0, uG, uV} ℂ G,
      X.IsSubquotient P → Nontrivial X → Nontrivial (J.obj X))
    (hfinite : repLength (J.obj P).representation ≠ ⊤)
    (hproper : repLength (J.obj W).representation < repLength (J.obj P).representation)
    (hbound : repLength (J.obj P).representation ≤
      repLength (J.obj S).representation + repLength (J.obj W).representation) :
    repLength P.representation = 2 := by
  have hq' : ¬ Function.Injective (SmoothRep.hom q) := fun hi => by
    let e := SmoothRep.mkIso ((SmoothRep.hom q).ofBijective ⟨hi, hq⟩)
    exact hproper.ne' (repLength_congr (SmoothRep.equivOfIso (J.mapIso e)))
  let U := (SmoothRep.hom q).ker
  let K := P.subrepresentation U
  let k := SmoothRep.subtype P U
  have hk : Function.Injective (SmoothRep.hom k) := SmoothRep.subtype_injective P U
  have hkq : LinearMap.range (SmoothRep.hom k).toLinearMap = LinearMap.ker (SmoothRep.hom q).toLinearMap :=
    Submodule.range_subtype _
  have hKfin : K.HasFiniteLength := Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective k hk hP
  have hKsub : K.IsSubquotient P := (show K.IsSubrepresentation P from ⟨k, hk⟩).isSubquotient
  have hKne : Nontrivial K := by
    obtain ⟨x, y, he, hne⟩ := Function.not_injective_iff.mp hq'
    have hxy : x - y ∈ U := by
      change SmoothRep.hom q (x - y) = 0
      rw [map_sub, he, sub_self]
    exact ⟨⟨⟨x - y, hxy⟩, 0, fun h => hne (sub_eq_zero.mp (congrArg Subtype.val h))⟩⟩
  let _ : Nontrivial K := hKne
  let fS := hS.finiteLengthSubobjectEmbedding hKfin (SmoothRep.hom k) hk
  let f : S ⟶ K := SmoothRep.ofHom fS.val
  have hf : Function.Injective (SmoothRep.hom f) := fS.property
  let V := (SmoothRep.hom f).range
  let Q := K.quotient V
  let p := SmoothRep.mkQ K V
  have hp : Function.Surjective (SmoothRep.hom p) := SmoothRep.mkQ_surjective K V
  have hfp : LinearMap.range (SmoothRep.hom f).toLinearMap = LinearMap.ker (SmoothRep.hom p).toLinearMap :=
    (Submodule.ker_mkQ V.toSubmodule).symm
  obtain ⟨hJk, hJkq, hJq⟩ := hJ K P W k q hk hq hkq
  obtain ⟨hJf, hJfp, hJp⟩ := hJ S K Q f p hf hp hfp
  have hsumP := repLength_eq_add_of_exact (SmoothRep.hom (J.map k)) (SmoothRep.hom (J.map q))
    hJk hJq hJkq
  have hsumK := repLength_eq_add_of_exact (SmoothRep.hom (J.map f)) (SmoothRep.hom (J.map p))
    hJf hJp hJfp
  have hfinW : repLength (J.obj W).representation ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite hproper.le
  have hKle : repLength (J.obj K).representation ≤ repLength (J.obj P).representation := by
    rw [hsumP]
    exact le_self_add
  have hSle : repLength (J.obj S).representation ≤ repLength (J.obj K).representation := by
    rw [hsumK]
    exact le_self_add
  have hfinS : repLength (J.obj S).representation ≠ ⊤ :=
    ne_top_of_le_ne_top hfinite (hSle.trans hKle)
  have hle : repLength (J.obj K).representation ≤ repLength (J.obj S).representation := by
    apply (ENat.add_le_add_iff_right hfinW).mp
    rwa [← hsumP]
  have hQzero : repLength (J.obj Q).representation = 0 := by
    apply le_antisymm _ zero_le
    apply (ENat.add_le_add_iff_left hfinS).mp
    rwa [← hsumK, add_zero]
  have hQsub : Q.IsSubquotient P := by
    have hQK : Q.IsSubquotient K := SmoothRep.isSubquotient_iff_exists.mpr
      ⟨K, 𝟙 K, p, Function.injective_id, hp⟩
    exact smoothSubquotientTransitivity ℂ G P K Q hQK hKsub
  have hQtriv : Subsingleton Q := by
    apply not_nontrivial_iff_subsingleton.mp
    intro hQne
    exact (not_subsingleton_iff_nontrivial.mpr (hdet Q hQsub hQne))
      (repLength_eq_zero_iff.mp hQzero)
  have hfs : Function.Surjective (SmoothRep.hom f) := fun z => by
    have hz : z ∈ LinearMap.ker (SmoothRep.hom p).toLinearMap := hQtriv.elim _ _
    rw [← hfp] at hz
    exact hz
  have hlenK : repLength K.representation = 1 :=
    (repLength_congr ((SmoothRep.hom f).ofBijective ⟨hf, hfs⟩)).symm.trans
      (repLength_eq_one_iff.mpr hS.1)
  rw [repLength_eq_add_of_exact _ _ hk hq hkq, hlenK, repLength_eq_one_iff.mpr hW]
  norm_num

namespace KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- A representation lies in the cuspidal induction range of a standard covered Levi if it is
an actual subquotient of induction of a cuspidal representation from that Levi. -/
def KPCuspidalInductionSubquotient {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
    (P : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)) : Prop :=
  letI := D.topology
  ∃ A : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I), IsKPStandardCuspidal σ D hn I A ∧
    P.IsSubquotient ((kpLeviInduction σ D hn hIK).obj A)

/-- The uniform Jacquet functor detects nonzero subquotients in the cuspidal induction range. -/
theorem KPCuspidalInductionSubquotient.uniformJacquet_nontrivial
    {I K : Finset (Fin (r - 1))} {hIK : I ⊆ K} {d : ℕ} (hd : 0 < d)
    (hI : ∀ i, (kpRootShape r I).size i = d)
    {P : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)}
    (hP : KPCuspidalInductionSubquotient σ D hn hIK P)
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K))
    (hX : letI := D.topology; X.IsSubquotient P)
    (hXne : letI := D.topology; Nontrivial X) :
    letI := D.topology
    Nontrivial ((kpLeviJacquet σ D hn hIK).obj X) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  obtain ⟨A, hA, hs⟩ := hP
  have ht := smoothSubquotientTransitivity ℂ (kpStandardLevi σ K)
    ((kpLeviInduction σ D hn hIK).obj A) P X hX hs
  have h := ht.of_iso_right (kpLeviJacquet_identityIso σ D hn K
    ((kpLeviInduction σ D hn hIK).obj A)).symm
  obtain ⟨_, hne⟩ := kpUniformJacquet_detects_nontrivial σ D hn kpLeviCuspidalGeometricLemma
    kpLeviParabolicStages I K K hIK Finset.Subset.rfl hd hI A hA X h hXne
  exact hne

set_option maxHeartbeats 1000000 in
/-- A finite-length representation in the uniform cuspidal induction range has length two
if its irreducible socle and proper irreducible head account for its uniform Jacquet length. -/
theorem KPCuspidalInductionSubquotient.repLength_eq_two_of_uniformJacquet_length_bound
    {I K : Finset (Fin (r - 1))} {hIK : I ⊆ K} {d : ℕ} (hd : 0 < d)
    (hI : ∀ i, (kpRootShape r I).size i = d)
    {P S W : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)}
    (hP : KPCuspidalInductionSubquotient σ D hn hIK P)
    (hfin : letI := D.topology; P.HasFiniteLength)
    (hS : letI := D.topology; Classification.IsIrreducibleSocle P.representation S.representation)
    (hW : letI := D.topology; Classification.IsIrreducibleHead P.representation W.representation)
    (hJfin : letI := D.topology; repLength ((kpLeviJacquet σ D hn hIK).obj P).representation ≠ ⊤)
    (hproper : letI := D.topology; repLength ((kpLeviJacquet σ D hn hIK).obj W).representation <
      repLength ((kpLeviJacquet σ D hn hIK).obj P).representation)
    (hbound : letI := D.topology; repLength ((kpLeviJacquet σ D hn hIK).obj P).representation ≤
      repLength ((kpLeviJacquet σ D hn hIK).obj S).representation +
        repLength ((kpLeviJacquet σ D hn hIK).obj W).representation) :
    letI := D.topology
    repLength P.representation = 2 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  obtain ⟨hWirr, q, hq, _⟩ := hW
  exact hS.repLength_eq_two_of_exactFunctor_length_bound (kpLeviJacquet σ D hn hIK)
    (kpLeviJacquet_isExact σ D hn hIK) hfin hWirr (SmoothRep.ofHom q) hq
    (hP.uniformJacquet_nontrivial σ D hn hd hI) hJfin hproper hbound

end KazhdanPatterson

end Langlands
