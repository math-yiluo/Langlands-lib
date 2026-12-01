import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.Representation.Hecke.CornerAction
import Langlands.Representation.Hecke.MassIndicatorProducts
import Langlands.Representation.Jacquet.IwahoriContractionAdmissibility
import Langlands.Representation.Jacquet.CanonicalLiftIntertwinerNaturalityProof
import Langlands.Representation.Jacquet.StationaryRangeLift
import Langlands.Representation.Jacquet.CompressionSplittingDuality
import Langlands.Representation.Hecke.LevelHeckeCornerComparisonProof

/-! # Twisted traces of compact compressions -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Hecke Jacquet

universe uG uV uQ

section LinearTrace

variable {X : Type uV} {Y : Type uQ} [AddCommGroup X] [AddCommGroup Y]
  [Module ℂ X] [Module ℂ Y] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]

/-- A finite-dimensional operator has the same trace as its descent by a
surjective map if some power of the operator annihilates the kernel. -/
private theorem trace_eq_of_nilpotent_on_kernel (q : X →ₗ[ℂ] Y)
    (hq : Function.Surjective q) (T : Module.End ℂ X) (S : Module.End ℂ Y)
    (h : q.comp T = S.comp q) (hn : ∃ r : ℕ, ∀ x ∈ q.ker, (T ^ r) x = 0) :
    LinearMap.trace ℂ X T = LinearMap.trace ℂ Y S := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hsec (y : Y) : q (s y) = y := LinearMap.congr_fun hs y
  let p : X →ₗ[ℂ] q.ker := (LinearMap.id - s.comp q).codRestrict q.ker (fun x => by
    change q (x - s (q x)) = 0
    rw [map_sub, hsec, sub_self])
  let i := q.ker.subtype
  have hsum : i.comp p + s.comp q = LinearMap.id := by
    ext x
    change x - s (q x) + s (q x) = x
    exact sub_add_cancel _ _
  have hpres (x : X) (hx : x ∈ q.ker) : T x ∈ q.ker := by
    have hx' : q x = 0 := hx
    have he := LinearMap.congr_fun h x
    change q (T x) = S (q x) at he
    change q (T x) = 0
    rw [he, hx', map_zero]
  let Tker : Module.End ℂ q.ker := T.restrict hpres
  have hker : p.comp (T.comp i) = Tker := by
    ext x
    change T (x : X) - s (q (T (x : X))) = T x
    rw [show q (T (x : X)) = 0 from hpres _ x.property, map_zero, sub_zero]
  have hquot : q.comp (T.comp s) = S := by
    rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc]
    ext y
    change S (q (s y)) = S y
    rw [hsec]
  have hnil : IsNilpotent Tker := by
    obtain ⟨r, hr⟩ := hn
    refine ⟨r, LinearMap.ext fun x => Subtype.ext ?_⟩
    change ((Tker ^ r) x : X) = 0
    have hpow (j : ℕ) (y : q.ker) : ((Tker ^ j) y : X) = (T ^ j) (y : X) := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        change T (((Tker ^ j) y : q.ker) : X) = _
        rw [ih]
    rw [hpow]
    exact hr _ x.property
  calc
    LinearMap.trace ℂ X T = LinearMap.trace ℂ X ((i.comp p + s.comp q).comp T) := by
      rw [hsum, LinearMap.id_comp]
    _ = LinearMap.trace ℂ q.ker Tker + LinearMap.trace ℂ Y S := by
      rw [LinearMap.add_comp, map_add]
      congr 1
      · rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm' (p.comp T) i,
          LinearMap.comp_assoc, hker]
      · rw [LinearMap.comp_assoc, LinearMap.trace_comp_comm' (q.comp T) s,
          LinearMap.comp_assoc, hquot]
    _ = _ := by
      rw [(LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero, zero_add]

end LinearTrace

section CompactCorners

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (μ : Measure G) [μ.IsHaarMeasure] (ρ : Representation ℂ G V)
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

/-- The test underlying an element of a compact-open Hecke corner. -/
private def cornerTest (f : HeckeAlgebra.Corner μ K hK) : SchwartzBruhat G :=
  HeckeAlgebra.toTestFunction μ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK f)

variable [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- For a corner test, the twisted finite-rank trace is computed on the compact-fixed
space as soon as the twisting map preserves that space. -/
private theorem twistedDistribution_corner (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    (hA : ∀ v ∈ fixedVectors ρ K.toSubgroup, A v ∈ fixedVectors ρ K.toSubgroup)
    (f : HeckeAlgebra.Corner μ K hK) :
    twistedDistribution μ ρ hρ A (cornerTest μ K hK f) =
      LinearMap.trace ℂ (fixedVectors ρ K.toSubgroup)
        ((cornerAction μ ρ hρ.1 K hK f).comp (A.restrict hA)) := by
  let : FiniteDimensional ℂ (fixedVectors ρ K.toSubgroup) := hρ.2 K
  rw [twistedDistribution_apply]
  have h : LinearMap.range ((integratedAction μ ρ hρ.1 (cornerTest μ K hK f)).comp A) ≤
      fixedVectors ρ K.toSubgroup := by
    rintro _ ⟨v, rfl⟩
    exact integratedAction_mem_fixedVectors μ ρ hρ.1 f.property (A v)
  rw [FiniteRankEnd.trace_eq_subspace _ (fixedVectors ρ K.toSubgroup) h]
  rfl

end CompactCorners

section Levels

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {K : OpenSubgroup G}

/-- The open subgroup of the literal Levi cut out by the ambient level. -/
def leviCornerLevel (K : OpenSubgroup G) (M : Subgroup G) : OpenSubgroup M :=
  K.comap M.subtype continuous_subtype_val

omit [IsTopologicalGroup G] in
private theorem twist_preserves_fixed (ρ : Representation ℂ G V) (θ : G ≃* G)
    (hθ : ∀ x, θ x ∈ K ↔ x ∈ K) (A : Module.End ℂ V)
    (hA : ∀ g v, A (ρ g v) = ρ (θ g) (A v)) :
    ∀ v ∈ fixedVectors ρ K.toSubgroup, A v ∈ fixedVectors ρ K.toSubgroup := by
  intro v hv k
  change ρ (k : G) (A v) = A v
  rw [← θ.apply_symm_apply (k : G), ← hA]
  exact congrArg A (hv ⟨θ.symm k, (hθ _).mp (by simpa only [MulEquiv.apply_symm_apply]
    using (show (k : G) ∈ K from k.property))⟩)

end Levels

section Permutation

open Langlands.Shimura.LevelHecke

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {K : OpenSubgroup G} {N M Nbar : Subgroup G} {a : M}

/-- The smoothness proof for the fixed-level permutation representation. -/
theorem isSmooth_levelPermutation (K : OpenSubgroup G) :
    IsSmooth (permRep ℂ K.toSubgroup) := Induction.isSmooth_permutation K.toSubgroup K.isOpen

/-- Eventual stabilization on the single compact permutation representation gives the
surjective stable-image quotient on that representation. -/
theorem stableImageJacquetMap_levelPermutation_surjective
    (hK : IsCompact (K : Set G)) (ha : IsIwahoriContraction K N M Nbar a.val)
    (hMN : M ≤ Subgroup.normalizer N)
    (h : CompactCompressionEventuallyStable (permRep ℂ K.toSubgroup)
      (isSmooth_levelPermutation K) K hK a.val) :
    Function.Surjective (stableImageJacquetMap (permRep ℂ K.toSubgroup)
      (isSmooth_levelPermutation K) K hK a.val N M hMN) := by
  have hs := compactCompressionSplits_of_eventuallyStable _ _ _ _ _ h
  obtain ⟨b, hb⟩ := h
  exact (stableImageJacquetMap_bijective_of_stationaryRanges _ _ hK ha hMN
    ⟨b, fun r hr => (hb r hr).1.symm.trans (hb b le_rfl).1⟩ hs).2

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G]
  [MeasurableSpace M] [BorelSpace M] [LocallyCompactSpace M]

set_option maxHeartbeats 700000 in
/-- A single stable-image lift on the compact permutation representation realizes
the unshifted trace of a Levi corner test on every admissible twisted pair. -/
theorem exists_twistedDistribution_corner_of_levelPermutation
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure M) [ν.IsHaarMeasure]
    (hK : IsCompact (K : Set G)) (hL : IsCompact (leviCornerLevel K M : Set M))
    (ha : IsIwahoriContraction K N M Nbar a.val) (hMN : M ≤ Subgroup.normalizer N)
    (hs : Function.Surjective (stableImageJacquetMap (permRep ℂ K.toSubgroup)
      (isSmooth_levelPermutation K) K hK a.val N M hMN))
    (θ : G ≃* G) (hθK : ∀ x, θ x ∈ K ↔ x ∈ K)
    (f : HeckeAlgebra.Corner ν (leviCornerLevel K M) hL) :
    ∃ g : HeckeAlgebra.Corner μ K hK,
      ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
        (hρ : IsAdmissible ρ) (hJ : IsAdmissible (action ρ N M hMN)) (A : Module.End ℂ V),
        (∀ x v, A (ρ x v) = ρ (θ x) (A v)) →
        ∀ B : Module.End ℂ (Coinvariants ρ N), (∀ v, mk ρ N (A v) = B (mk ρ N v)) →
          twistedDistribution μ ρ hρ A (cornerTest μ K hK g) =
            twistedDistribution ν (action ρ N M hMN) hJ B
              (cornerTest ν (leviCornerLevel K M) hL f) := by
  let L := leviCornerLevel K M
  let P := permRep ℂ K.toSubgroup
  let hP := isSmooth_levelPermutation K
  let δ := unitElement (R := ℂ) K.toSubgroup
  let qP := fixedJacquetMap P N M hMN K.toSubgroup
  let JP := action P N M hMN
  let hJP := isSmooth_action P N M hMN hP
  let UP := cornerAction ν JP hJP L hL f
  obtain ⟨w, hw⟩ := hs (UP (qP δ))
  change qP w.val = UP (qP δ) at hw
  let c := LevelHeckeAlgebra.ofHeckeSpace (R := ℂ) K.toSubgroup w.val
  let g := LevelCorner.toCorner μ K hK c
  refine ⟨g, ?_⟩
  have hg : cornerAction μ P hP K hK g δ = w.val := by
    apply Subtype.ext
    change (cornerAction μ P hP K hK g δ : G ⧸ K.toSubgroup →₀ ℂ) = w.val.val
    rw [cornerAction_apply]
    have h := LevelCorner.toCorner_action μ K hK P hP c δ
    rw [← h]
    exact congrArg Subtype.val (heckeAct_permRep_unitElement K.toSubgroup K.toSubgroup w.val)
  intro V _ _ ρ hρ hJ A hA B hB
  let J := action ρ N M hMN
  let X := fixedVectors ρ K.toSubgroup
  let Y := fixedVectors J L.toSubgroup
  let q : X →ₗ[ℂ] Y := fixedJacquetMap ρ N M hMN K.toSubgroup
  let T := cornerAction μ ρ hρ.1 K hK g
  let S := cornerAction ν J hJ.1 L hL f
  let Z := stableImage ρ hρ.1 K hK a.val
  let e := stableImageJacquetMap ρ hρ.1 K hK a.val N M hMN
  have hf := hρ.2 K
  have hfJ := hJ.2 L
  have he : Function.Bijective e :=
    stableImageJacquetMap_bijective_of_iwahoriContraction ρ hρ.1 hK ha hMN hf
  have hq : Function.Surjective q := fun y =>
    let ⟨z, hz⟩ := he.2 y
    ⟨z.val, hz⟩
  have hT (v : X) : T v ∈ Z ∧ q (T v) = S (q v) := by
    let F := frobenius ρ v
    let FK := fixedVectorsMap F K.toSubgroup
    let FJ := fixedVectorsMap (Jacquet.map N M hMN F) L.toSubgroup
    have hv : FK δ = v := Subtype.ext (frobenius_unitElement ρ v)
    have hn (x : fixedVectors P K.toSubgroup) : q (FK x) = FJ (qP x) :=
      fixedJacquetMap_natural P ρ K.toSubgroup N M hMN F x
    have hT' : FK w.val = T v := by
      rw [← hg, cornerAction_intertwiner μ P hP K hK hρ.1 F g δ, hv]
    refine ⟨?_, ?_⟩
    · rw [← hT']
      exact fixedVectorsMap_mem_stableImage P ρ hP hρ.1 K hK a.val F w.val w.property
    · rw [← hT', hn, hw]
      have hc : FJ (UP (qP δ)) = S (FJ (qP δ)) :=
        cornerAction_intertwiner ν JP hJP L hL hJ.1 (Jacquet.map N M hMN F) f (qP δ)
      rw [hc, ← hn, hv]
  have hAK : ∀ v ∈ X, A v ∈ X := twist_preserves_fixed ρ θ hθK A hA
  let AK : Module.End ℂ X := A.restrict hAK
  have hBL : ∀ y ∈ Y, B y ∈ Y := by
    intro y hy
    obtain ⟨v, hv⟩ := hq ⟨y, hy⟩
    have hv' : mk ρ N (v : V) = y := congrArg Subtype.val hv
    rw [← hv', ← hB]
    exact (q (AK v)).property
  let BL : Module.End ℂ Y := B.restrict hBL
  have hqA (v : X) : q (AK v) = BL (q v) := Subtype.ext (hB (v : V))
  have hsem : q.comp (T.comp AK) = (S.comp BL).comp q := by
    apply LinearMap.ext
    intro v
    change q (T (AK v)) = S (BL (q v))
    rw [(hT (AK v)).2, hqA]
  have hnil : ∃ r : ℕ, ∀ v ∈ q.ker, ((T.comp AK) ^ r) v = 0 := by
    refine ⟨1, fun v hv => ?_⟩
    have hv0 : q v = 0 := hv
    have hz : q (T (AK v)) = 0 := by rw [(hT (AK v)).2, hqA, hv0, map_zero, map_zero]
    have he0 : e ⟨T (AK v), (hT (AK v)).1⟩ = e 0 := by
      rw [map_zero]
      exact hz
    rw [pow_one]
    exact congrArg Subtype.val (he.1 he0)
  rw [twistedDistribution_corner μ ρ K hK hρ A hAK,
    twistedDistribution_corner ν J L hL hJ B hBL]
  exact trace_eq_of_nilpotent_on_kernel q hq (T.comp AK) (S.comp BL) hsem hnil

end Permutation

end Langlands.BaseChange
