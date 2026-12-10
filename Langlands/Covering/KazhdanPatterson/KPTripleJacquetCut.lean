import Langlands.Covering.KazhdanPatterson.KPIdentityRefinementBlockInduction
import Langlands.Covering.KazhdanPatterson.KPRankwiseJacquetPrescribedTensor
import Langlands.Covering.KazhdanPatterson.KPOneBlockMetaplecticTensor

/-! # A Jacquet cut for a product with three refined factors -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Geometric
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open CuspidalSupport.LeviAdmissibility (oneBlock)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPFamilyRep K H c ε D s
set_option quotPrecheck false in
local notation "𝓛" s:max Q:max => KPGenuineLeviSmoothRep (𝒢 s) (D s).topology ε Q
local notation "𝓜" => KPShapeComparison (K := K) (H := H) (c := c)

/-- The length of the relative Jacquet module is the product of the lengths
of the block Jacquet modules. -/
def HasKPRankwiseJacquetLength {r : ℕ} (B : BlockShape r) (S : BlockRefinement B)
    (π : ∀ i : Fin B.length, 𝓡 (B.size i)) (τ : 𝓛 r B) : Prop :=
  (letI := (D r).topology;
    repLength ((refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj τ.obj).representation) =
    ∏ i : Fin B.length, (letI := (D (B.size i)).topology;
      repLength ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj
        (π i)).obj.representation)

private theorem tensor_transport {r : ℕ} {Q R : BlockShape r} (h : Q = R)
    (mQ : 𝓜 Q) (mR : 𝓜 R) (hQ : 0 < Q.length) (hR : 0 < R.length)
    {α : ∀ k : Fin Q.length, 𝓡 (Q.size k)} {β : ∀ k : Fin R.length, 𝓡 (R.size k)}
    (hαβ : HEq α β) {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} (A : 𝓛 r Q)
    (hAmtp : IsGenuineMetaplecticTensorProduct Q n (𝒢 r) hn (D r) ε
      (fun k => K (Q.size k)) H c mQ hA (fun k => D (Q.size k)) hQ α ω A) :
    ∃ A' : 𝓛 r R, IsGenuineMetaplecticTensorProduct R n (𝒢 r) hn (D r) ε
        (fun k => K (R.size k)) H c mR hA (fun k => D (R.size k)) hR β ω A' ∧
      letI := (D r).topology
      Nonempty (A.obj ≅ (h.symm ▸ A'.obj)) := by
  subst R
  obtain rfl := eq_of_heq hαβ
  exact ⟨A, (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn)
    (hexp := hA) (hB := hQ) (m := mQ) (m' := mR) (π := α) (ω := ω) (τ := A)).mp hAmtp,
    ⟨Iso.refl _⟩⟩

private theorem weakSupport_transport {s t : ℕ} (h : s = t) {V : 𝓡 s} {W : 𝓡 t}
    (hVW : HEq V W) {S : Multiset (KPWeakClass hn K H c D ε)}
    (hV : IsKPWeakCuspidalSupport hn hA K H c D ε V S) :
    IsKPWeakCuspidalSupport hn hA K H c D ε W S := by
  subst t
  obtain rfl := eq_of_heq hVW
  exact hV

private theorem uniformRefinementBlockScalar_of_singletonSupport
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {r : ℕ} (C : BlockShape r) (T : BlockRefinement C) (i : Fin C.length)
    (m : 𝓜 (C.flatten T)) (hpos : 0 < (C.flatten T).length)
    (A : 𝓛 r (C.flatten T)) (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (β : ∀ k : Fin (C.flatten T).length, 𝓡 ((C.flatten T).size k))
    (hβ : ∀ k, letI := (D ((C.flatten T).size k)).topology; (β k).obj.IsIrreducible)
    (hAmtp : IsGenuineMetaplecticTensorProduct (C.flatten T) n (𝒢 r) hn (D r) ε
      (fun k => K ((C.flatten T).size k)) H c m hA (fun k => D ((C.flatten T).size k)) hpos β ω A)
    {x : KPWeakClass hn K H c D ε} {a : Fˣ} {b : ℝ}
    (hmod : ‖kpWeakClassScalarValue hn K H c D ε hA a x‖ = b)
    (hsup : ∀ j : Fin (T i).length, IsKPWeakCuspidalSupport hn hA K H c D ε
      (β (C.flattenBlockEquiv T ⟨i, j⟩)) {x}) :
    HasKPUniformRefinementBlockScalar K H c ε C T (D r) m A i a b := by
  let k (j : Fin (T i).length) := C.flattenBlockEquiv T ⟨i, j⟩
  refine ⟨fun j => (ε.val (coverScalarPower (𝒢 ((C.flatten T).size (k j))) n a).left : ℂ) *
    kpWeakClassScalarValue hn K H c D ε hA a x, fun j => ?_, fun j v => ?_⟩
  · rw [norm_mul, norm_coverScalarPower_coefficient hn K H c ε hA, one_mul, hmod]
  · simpa only [Multiset.map_singleton, Multiset.prod_singleton] using
      hAmtp.blockScalarPower_action_of_weakSupport hn K H c D ε hA
        (fun s Q hs => hcalc.mapData s hs Q) (C.flatten T) hpos β m ω A (k j) (hβ _) (hsup j) a v

private theorem isIrreducible_blockInduction_of_heq {r s : ℕ}
    {C' : BlockShape r} {T' : BlockRefinement C'} (i : Fin C'.length)
    {τ : ∀ j : Fin C'.length,
      KPGenuineLeviSmoothRep.{u, u} (𝒢 (C'.size j)) (D (C'.size j)).topology ε (T' j)}
    {Q : BlockShape s} {A : KPGenuineLeviSmoothRep.{u, u} (𝒢 s) (D s).topology ε Q}
    (hs : C'.size i = s) (hQ : HEq (T' i) Q) (hτ : HEq (τ i) A)
    (hblocks : HasIrreducibleNormalizedBlockInductions C' T' K H c hn D ε τ) :
    letI := (D s).topology
    ((kpNormalizedInduction (𝒢 s) (D s) hn ε Q).obj A).obj.IsIrreducible := by
  subst s
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hτ
  exact hblocks i

section Triple

variable {r p q d : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (h : p + q + d = r)

set_option quotPrecheck false in
local notation "B" => BlockShape.ofPair p (q + d) hp (Nat.add_pos_left hq d)
  ((Nat.add_assoc p q d).symm.trans h)
local notation "C" => BlockShape.ofPair (p + q) d (Nat.add_pos_left hp q) hd h
local notation "S" => rightTripleRefinement hp hq hd h
local notation "T₀" => leftTripleRefinement hp hq hd h
local notation "Q₁" => BlockShape.ofPair p q hp hq rfl
local notation "Q₂" => BlockShape.ofPair q d hq hd rfl
local notation "pairPQ" => blockPairFamily (T := fun s => 𝓡 s) hp hq rfl
local notation "pairQD" => blockPairFamily (T := fun s => 𝓡 s) hq hd rfl
set_option quotPrecheck false in
local notation "pairB" => blockPairFamily (T := fun s => 𝓡 s) hp (Nat.add_pos_left hq d)
  ((Nat.add_assoc p q d).symm.trans h)

set_option maxHeartbeats 4500000 in
/-- Let `X`, `Y`, and `V` be irreducible of positive ranks `p`, `q`, and `d`.
Suppose `X × Z` is irreducible and the normalized `(q,d)`-Jacquet module
of `Z` is a genuine metaplectic tensor of `Y` and `V`. The weak cuspidal
support of `X × Z` consists of the singleton class of `V` and the remaining
entries, all of rank `d`. For a fixed scalar, that class has positive
modulus strictly below those of the remaining entries. The relative Jacquet
length formula for every inducing tensor of `X × Z` on the right refinement,
the product calculus, and tensor-factor comparison imply irreducibility of
every normalized product `X × Y`. -/
theorem isIrreducible_leftProduct_of_rightJacquet
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (X : 𝓡 p) (Y : 𝓡 q) (V : 𝓡 d) (Z : 𝓡 (q + d))
    (hX : letI := (D p).topology; X.obj.IsIrreducible)
    (hY : letI := (D q).topology; Y.obj.IsIrreducible)
    (hV : letI := (D d).topology; V.obj.IsIrreducible)
    (hVsup : IsKPWeakCuspidalSupport hn hA K H c D ε V {kpWeakClassOf hn K H c D ε V hV})
    (mZ : 𝓜 Q₂) (ωZ : Subgroup.center (𝒢 (q + d)).Extension →* ℂˣ)
    (hZ : IsGenuineMetaplecticTensorProduct Q₂ n (𝒢 (q + d)) hn (D (q + d)) ε
      (fun k => K ((Q₂).size k)) H c mZ hA (fun k => D ((Q₂).size k)) Nat.two_pos
      (pairQD Y V) ωZ ((kpNormalizedJacquet (𝒢 (q + d)) (D (q + d)) hn ε Q₂).obj Z))
    (hlength : ∀ (m : 𝓜 B) (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ) (τ : 𝓛 r B),
      IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε
        (fun k => K ((B).size k)) H c m hA (fun k => D ((B).size k)) Nat.two_pos (pairB X Z) ω τ →
      HasKPRankwiseJacquetLength hn K H c D ε B S (pairB X Z) τ)
    {ωP : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P : 𝓡 r}
    (hP : IsKPInducedProduct hn hA K H c D ε B Nat.two_pos (pairB X Z) ωP P)
    (hPirr : letI := (D r).topology; P.obj.IsIrreducible)
    {rest : Multiset (KPWeakClass hn K H c D ε)} {a : Fˣ} {b : ℝ}
    (hU : IsKPWeakCuspidalSupport hn hA K H c D ε P ({kpWeakClassOf hn K H c D ε V hV} + rest))
    (hcut : HasKPWeakSupportScalarCut hn K H c D ε hA d d a b
      {kpWeakClassOf hn K H c D ε V hV} rest)
    {ωW : Subgroup.center (𝒢 (p + q)).Extension →* ℂˣ} {W : 𝓡 (p + q)}
    (hW : IsKPInducedProduct hn hA K H c D ε Q₁ Nat.two_pos (pairPQ X Y) ωW W) :
    letI := (D (p + q)).topology
    W.obj.IsIrreducible := by
  let hr : 0 < r := by omega
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let : NeZero n := ⟨fun hzero => hn (by simp [hzero])⟩
  let : Countable (rootsOfUnity n F) := Finite.to_countable
  obtain ⟨mP, τP, hτP, ⟨eP⟩⟩ := hP
  obtain ⟨mW, τW, hτW, ⟨eW⟩⟩ := hW
  obtain ⟨mB, hmB⟩ := hcalc.mapData r hr B
  let mRowS (i : Fin (B).length) : 𝓜 (S i) :=
    (hcalc.mapData ((B).size i) ((B).positive i) (S i)).choose
  have hmRowS (i : Fin (B).length) (g) : (mRowS i).cochain g = 1 :=
    (hcalc.mapData ((B).size i) ((B).positive i) (S i)).choose_spec g
  let mRowT (i : Fin (C).length) : 𝓜 (T₀ i) :=
    (hcalc.mapData ((C).size i) ((C).positive i) (T₀ i)).choose
  have hmRowT (i : Fin (C).length) (g) : (mRowT i).cochain g = 1 :=
    (hcalc.mapData ((C).size i) ((C).positive i) (T₀ i)).choose_spec g
  let hS := rightTripleRefinement_length_pos hp hq hd h
  let hT := leftTripleRefinement_length_pos hp hq hd h
  let hSpos : 0 < ((B).flatten S).length := by rw [rightTriple_flatten_length]; decide
  let hTpos : 0 < ((C).flatten T₀).length := by rw [leftTriple_flatten_length]; decide
  obtain ⟨mS, hmS⟩ := hcalc.mapData r hr ((B).flatten S)
  obtain ⟨mT, hmT⟩ := hcalc.mapData r hr ((C).flatten T₀)
  let α := rightTripleFactors hp hq hd h X Y V
  let γ := leftTripleFactors hp hq hd h X Y V
  let β := flattenedRankRep K H c D ε C T₀ γ
  let Irr (s : ℕ) (U : 𝓡 s) : Prop := letI := (D s).topology; U.obj.IsIrreducible
  have hα := rightTripleFactors_forall hp hq hd h Irr hX hY hV
  have hγ := leftTripleFactors_forall hp hq hd h Irr hX hY hV
  have hβ := flattenedRankRep_isIrreducible K H c D ε C T₀ γ hγ
  obtain ⟨ωX, hωX⟩ := exists_centralCharacter_of_irreducible_localCover (𝒢 p) (D p) X.obj hX
  obtain ⟨ωV, hωV⟩ := exists_centralCharacter_of_irreducible_localCover (𝒢 d) (D d) V.obj hV
  have hrowS : HasKPRankwiseJacquetTensors hn K H c D ε hA B S mRowS hS (pairB X Z) α := by
    intro i
    fin_cases i
    · refine ⟨ωX, ?_⟩
      exact isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape K hn H c ε D hA hp _
        rfl _ (hmRowS (0 : Fin 2)) _ _ X HEq.rfl hX ωX hωX
    · refine ⟨ωZ, ?_⟩
      exact (isGenuineMetaplecticTensorProduct_iff_of_comparison Q₂ n (𝒢 (q + d)) hn
        (D (q + d)) ε _ H c mZ (mRowS (1 : Fin 2)) hA (fun k => D ((Q₂).size k))
        Nat.two_pos (pairQD Y V) ωZ _).mp hZ
  have hτB := (isGenuineMetaplecticTensorProduct_iff_of_comparison B n (𝒢 r) hn (D r) ε
    _ H c mP mB hA (fun k => D ((B).size k)) Nat.two_pos (pairB X Z) ωP τP).mp hτP
  obtain ⟨A, ω, ⟨eA⟩, hAmtp⟩ := exists_genuineTensor_refinedJacquet_flattenedRankRep
    hn K H c D ε hA B S hfac mB mRowS mS Nat.two_pos hS hSpos hmB hmRowS hmS
    (pairB X Z) α hα τP ωP hτB hrowS (hlength mB ωP τP hτB)
  let hflat : (B).flatten S = (C).flatten T₀ :=
    (rightTriple_flatten hp hq hd h).trans (leftTriple_flatten hp hq hd h).symm
  have hroots : BlockShape.leviRootSubsetEquiv r ((B).flatten S) =
      BlockShape.leviRootSubsetEquiv r B ∩ BlockShape.leviRootSubsetEquiv r C := by
    rw [rightTriple_flatten]
    exact leviRootSubsetEquiv_ofTriple_eq_inter hp hq hd h
  have hFactors : HEq (flattenedRankRep K H c D ε B S α) β :=
    (rightTripleFactors_flatten_heq hp hq hd h X Y V).trans
      (leftTripleFactors_flatten_heq hp hq hd h X Y V).symm
  obtain ⟨A', hA'mtp, ⟨eA'⟩⟩ := tensor_transport hn K H c D ε hA
    hflat mS mT hSpos hTpos hFactors A hAmtp
  let τT (i : Fin (C).length) : 𝓛 ((C).size i) (T₀ i) :=
    Fin.cons (α := fun j : Fin 2 => 𝓛 ((C).size j) (T₀ j))
      τW (Fin.cons ((kpNormalizedJacquet (𝒢 d) (D d) hn ε (oneBlock d hd)).obj V) finZeroElim) i
  let ωT (i : Fin (C).length) : Subgroup.center (𝒢 ((C).size i)).Extension →* ℂˣ :=
    Fin.cons (α := fun j : Fin 2 => Subgroup.center (𝒢 ((C).size j)).Extension →* ℂˣ)
      ωW (Fin.cons ωV finZeroElim) i
  have hnest (i : Fin (C).length) : nestedRankRep C T₀ K H c ε D β i = γ i :=
    funext (nestedRankRep_flattenedRankRep K H c D ε C T₀ γ i)
  have hrowT (i : Fin (C).length) :
      IsGenuineMetaplecticTensorProduct (T₀ i) n (𝒢 ((C).size i)) hn (D ((C).size i)) ε
        (fun k => K ((T₀ i).size k)) H c (mRowT i) hA (fun k => D ((T₀ i).size k))
        (hT i) (nestedRankRep C T₀ K H c ε D β i) (ωT i) (τT i) := by
    rw [hnest]
    fin_cases i
    · exact (isGenuineMetaplecticTensorProduct_iff_of_comparison Q₁ n (𝒢 (p + q)) hn
        (D (p + q)) ε _ H c mW (mRowT (0 : Fin 2)) hA (fun k => D ((Q₁).size k))
        Nat.two_pos (pairPQ X Y) ωW τW).mp hτW
    · exact isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape K hn H c ε D hA hd _
        rfl _ (hmRowT (1 : Fin 2)) _ _ V HEq.rfl hV ωV hωV
  let last : Fin 2 := 1
  let E (j : Fin (T₀ last).length) := (C).flattenBlockEquiv T₀ ⟨last, j⟩
  let x := kpWeakClassOf hn K H c D ε V hV
  have hmod : ‖kpWeakClassScalarValue hn K H c D ε hA a x‖ = b :=
    (hcut.2.2.2.1 x (Multiset.mem_singleton_self x)).2
  have hsup (j : Fin (T₀ last).length) :
      IsKPWeakCuspidalSupport hn hA K H c D ε (β (E j)) {x} := by
    have hRank : ((C).flatten T₀).size (E j) = d := (C).flatten_size_flattenBlockEquiv T₀ ⟨last, j⟩
    have hVγ : HEq V (γ last j) := HEq.rfl
    have hVβ : HEq V (β (E j)) := hVγ.trans
      ((heq_of_eq (congrFun (hnest last).symm j)).trans (nestedRankRep_heq C T₀ K H c ε D β last j))
    exact weakSupport_transport hn K H c D ε hA hRank.symm hVβ hVsup
  have hScalar := uniformRefinementBlockScalar_of_singletonSupport hn K H c D ε hA
    hcalc C T₀ last mT hTpos A' ω β hβ hA'mtp hmod hsup
  have hcount : (T₀ last).length = ({x} : Multiset _).card := rfl
  let eCommon : (refinedCoveredFineJacquetFunctor B S (𝒢 r) (D r) hn).obj τP.obj ≅
      (hflat.symm ▸ A'.obj) := eA ≪≫ eA'
  let ePobj : ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τP).obj ≅ P.obj :=
    (ObjectProperty.ι _).mapIso eP
  have hblocks : HasIrreducibleNormalizedBlockInductions C T₀ K H c hn D ε τT :=
    isIrreducible_blockInduction_of_identityRefinement hn K H c D ε hA
      hcalc hr B C rfl S T₀ hflat hroots τP P hPirr ePobj (least := {x}) (rest := rest)
      hU (i := last) (d := d) (a := a) (b := b) hcut hcount mT hmT hTpos A' eCommon
      β hβ ω hA'mtp hScalar mRowT hmRowT hT τT ωT hrowT
  have hWblock := isIrreducible_blockInduction_of_heq hn K H c D ε
    (C' := C) (T' := T₀) (0 : Fin 2) (Q := Q₁) (A := τW) rfl HEq.rfl HEq.rfl hblocks
  exact kpGenuine_isIrreducible_of_iso eW hWblock

end Triple

end Langlands.KazhdanPatterson
