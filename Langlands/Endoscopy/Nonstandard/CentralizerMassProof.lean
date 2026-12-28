import Langlands.Endoscopy.Nonstandard.UnitRealizationMasses
import Langlands.Endoscopy.Nonstandard.TripleAssemblyProof
import Langlands.Endoscopy.LieKernel.CartanExponentialProof
import Langlands.Endoscopy.LieKernel.ToralRepsProof
import Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof
import Langlands.Endoscopy.Weighted.RegularToralStabilizerProof
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.Endoscopy.Weighted.TorusPositiveProof
import Langlands.Ngo.Nonstandard.HaarTransportProof
import Langlands.Ngo.Nonstandard.ProPPowerProof
import Langlands.GroupTheory.ProPCompactSubgroups
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # Equal positive masses from the stabilizer comparison -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Weighted
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory Filter Langlands.Cohomology
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie
  Weighted.RationalLie _root_.Topology

open private Langlands.Endoscopy.Weighted.RationalLie.TorusChart.stabilizer_chart from
  Langlands.Endoscopy.Weighted.CoverTorusMeasuresProof

namespace CentralizerMass

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

section Groups

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

/-- A continuous homomorphism preserves convergence of iterated powers to one. -/
theorem tendsto_pow_map (f : G →* H) (hf : Continuous f) {q : ℕ} {x : G}
    (hx : Tendsto (fun n : ℕ => x ^ (q ^ n)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => f x ^ (q ^ n)) atTop (𝓝 1) := by
  have h := (hf.tendsto 1).comp hx
  simpa only [Function.comp_def, map_pow, map_one] using h

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]

/-- Two homomorphisms whose composites are a power prime to `p` restrict to a
bijection between pro-`p` subgroups that they map into each other. -/
theorem bijOn_of_power {p m : ℕ} {P : Subgroup G} {Q : Subgroup H}
    (hP : IsProPSubgroup p P) (hQ : IsProPSubgroup p Q) (hm : p.Coprime m)
    (f : G →* H) (g : H →* G) (hfP : ∀ x ∈ P, f x ∈ Q) (hgQ : ∀ y ∈ Q, g y ∈ P)
    (hgf : ∀ x, g (f x) = x ^ m) (hfg : ∀ y, f (g y) = y ^ m) :
    Set.BijOn f P Q := by
  have bP := Langlands.Ngo.Nonstandard.proPPower P p m hP hm
  have bQ := Langlands.Ngo.Nonstandard.proPPower Q p m hQ hm
  refine ⟨fun x hx => hfP x hx, fun x hx x' hx' h => bP.injOn hx hx' ?_, fun y hy => ?_⟩
  · rw [← hgf, ← hgf, h]
  · obtain ⟨y', hy', rfl⟩ := bQ.surjOn hy
    exact ⟨g y', hgQ y' hy', hfg y'⟩

end Groups

section Chart

variable {L G : Type*} [AddCommGroup L] [Group G] [TopologicalSpace L] [TopologicalSpace G]

/-- A chart turns integral multiples into powers. -/
theorem chart_nsmul (c : RationalLie.SubgroupExp L G) {V : L} (hV : V ∈ c.src) (k : ℕ) :
    c.f (k • V) = c.f V ^ k := by
  induction k with
  | zero => rw [zero_smul, pow_zero, c.zero]
  | succ k ih => rw [succ_nsmul, c.add _ (c.src.nsmul_mem hV k) _ hV, ih, pow_succ]

/-- A chart sends negatives to inverses. -/
theorem chart_neg (c : RationalLie.SubgroupExp L G) {V : L} (hV : V ∈ c.src) :
    c.f (-V) = (c.f V)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← c.add _ (c.src.neg_mem hV) _ hV, neg_add_cancel, c.zero]

/-- The image of an additive subgroup of the source is a subgroup. -/
def chartImage (c : RationalLie.SubgroupExp L G) (W : AddSubgroup L) (hW : W ≤ c.src) :
    Subgroup G where
  carrier := c.f '' W
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, W.add_mem ha hb, c.add a (hW ha) b (hW hb)⟩
  one_mem' := ⟨0, W.zero_mem, c.zero⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, W.neg_mem ha, chart_neg c (hW ha)⟩

/-- The points of the source whose image lies in a given subgroup. -/
def chartPreimage (c : RationalLie.SubgroupExp L G) (U : Subgroup G) : AddSubgroup L where
  carrier := (c.src : Set L) ∩ c.f ⁻¹' (U : Set G)
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨c.src.add_mem ha hb, ?_⟩
    change c.f (a + b) ∈ U
    rw [c.add a ha b hb]
    exact U.mul_mem ha' hb'
  zero_mem' := ⟨c.src.zero_mem, by change c.f 0 ∈ U; rw [c.zero]; exact U.one_mem⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨c.src.neg_mem ha, ?_⟩
    change c.f (-a) ∈ U
    rw [chart_neg c ha]
    exact U.inv_mem ha'

end Chart

section Cartan
open scoped LieKernel.Instances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The centralizer of a rational Lie element is a locally compact, second
countable Hausdorff additive group. -/
theorem cartan_top (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (x : RationalLie.Space G) :
    IsTopologicalAddGroup (LieKernel.Cartan G x) ∧ T2Space (LieKernel.Cartan G x) ∧
      LocallyCompactSpace (LieKernel.Cartan G x) ∧
      SecondCountableTopology (LieKernel.Cartan G x) := by
  obtain ⟨_, _, _⟩ := LieKernel.CartanExponentialProof.lie_top (G := G)
  have : IsModuleTopology F (RationalLie.Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (RationalLie.Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have hC := LieKernel.CartanExponentialProof.cartan_closed (G := G) x
  exact ⟨inferInstance, inferInstance, hC.isClosedEmbedding_subtypeVal.locallyCompactSpace,
    hC.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology⟩

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- A linear isomorphism between rational Lie centralizers is continuous: it
extends to a linear map of the ambient Lie algebras, which is continuous for the
module topologies. -/
theorem cartanEquiv_continuous {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {x : RationalLie.Space G}
    {y : RationalLie.Space H} (e : LieKernel.Cartan G x ≃ₗ[F] LieKernel.Cartan H y) :
    Continuous e := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((LieKernel.Cartan H y).subtype ∘ₗ e.toLinearMap)
  have : IsModuleTopology F (RationalLie.Space G) := ⟨rfl⟩
  have : IsModuleTopology F (RationalLie.Space H) := ⟨rfl⟩
  have hgc : Continuous g := IsModuleTopology.continuous_of_linearMap g
  have hfun : (fun v : LieKernel.Cartan G x =>
      ((e v : LieKernel.Cartan H y) : RationalLie.Space H)) = g ∘ Subtype.val :=
    funext fun v => (LinearMap.congr_fun hg v).symm
  have hm : Continuous fun v : LieKernel.Cartan G x =>
      ((e v : LieKernel.Cartan H y) : RationalLie.Space H) := by
    rw [hfun]
    exact hgc.comp continuous_subtype_val
  exact hm.subtype_mk _

end Cartan

section Mass

attribute [local instance] pointTopology pointMeasurable Nonstandard.lieTopology
  Nonstandard.lieMeasurable Nonstandard.pointBorel Nonstandard.pointTopGroup
attribute [local instance high] Nonstandard.quotientMeasurable

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [Field K] [CharZero K] [Algebra F K] [IsAlgClosure F K]

omit [CharZero K] in
/-- The positive part of the stabilizer of a rational point of a regular toral
class is an open pro-`p` subgroup. -/
theorem positive_subgroup {A : DiagramPinned F K} {X : ToralPoint A.datum K}
    (hX : ToralRegular X) {Y : A.lie} (hY : Y ∈ stableToralClass A.pin X) :
    ∃ P : Subgroup (MulAction.stabilizer (rationalPoints A.group) Y),
      (P : Set (MulAction.stabilizer (rationalPoints A.group) Y)) = positiveStabilizer A Y ∧
      IsOpen (P : Set (MulAction.stabilizer (rationalPoints A.group) Y)) ∧
      IsProPSubgroup (ringChar 𝓀[F]) P := by
  obtain ⟨T, j, hj, hrep⟩ := (regularToralStabilizer A.pin X hX Y hY).1
  have hT : IsTorus T.toGrp := hj.1
  have : IsAffine T.X.left := hT.isMultiplicativeType.isAffine
  have : IsAffine A.group.X.left := isAffine_of_isAffineHom A.group.X.hom
  obtain ⟨f, -⟩ := (RationalLie.stabilizerStatement A.group Y).2 j hj.2.1 hrep
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  obtain ⟨ho, hp, -⟩ := torusPositive_properties T hT
  let Q := torusPositive T hT
  let P := Q.comap f.symm.toMulEquiv.toMonoidHom
  have heq : (P : Set (MulAction.stabilizer (rationalPoints A.group) Y)) =
      positiveStabilizer A Y := by
    ext x
    change Tendsto (fun n : ℕ => f.symm x ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ => x ^ (ringChar 𝓀[F] ^ n)) atTop (𝓝 1)
    constructor
    · intro h
      simpa only [Function.comp_def, map_pow, map_one, ContinuousMulEquiv.apply_symm_apply] using
        ((show Continuous f from f.continuous).tendsto 1).comp h
    · intro h
      simpa only [Function.comp_def, map_pow, map_one] using
        ((show Continuous f.symm from f.symm.continuous).tendsto 1).comp h
  have hc : IsCompact (P : Set (MulAction.stabilizer (rationalPoints A.group) Y)) :=
    f.symm.toHomeomorph.isCompact_preimage.mpr (isCompact_iff_compactSpace.mpr hp.compactSpace)
  refine ⟨P, heq, ho.preimage f.symm.continuous, ?_⟩
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp
  refine hp.of_isEmbedding (f.symm.toMulEquiv.toMonoidHom.subgroupComap Q) ?_ hc
  exact (f.symm.toHomeomorph.isEmbedding.comp Topology.IsEmbedding.subtypeVal).codRestrict _
    (fun x => x.2)

omit [CharZero F] in
/-- The rational stabilizer of a Lie element is a locally compact, second
countable Hausdorff group. -/
theorem stabilizer_top (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (x : Additive (lieKernel G F)) :
    T2Space (MulAction.stabilizer (rationalPoints G) x) ∧
      LocallyCompactSpace (MulAction.stabilizer (rationalPoints G) x) ∧
      SecondCountableTopology (MulAction.stabilizer (rationalPoints G) x) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_secondCountableTopology F G
  have hS := (RationalLie.stabilizerStatement G x).1
  exact ⟨inferInstance, hS.isClosedEmbedding_subtypeVal.locallyCompactSpace,
    hS.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology⟩

omit [CharZero F] [CharZero K] [IsAlgClosure F K] in
/-- The centralizer of a Lie element is a locally compact, second countable
Hausdorff additive group. -/
theorem centralizer_top (A : DiagramPinned F K) (Y : A.lie) :
    IsTopologicalAddGroup (centralizerLie A Y) ∧ T2Space (centralizerLie A Y) ∧
      LocallyCompactSpace (centralizerLie A Y) ∧ SecondCountableTopology (centralizerLie A Y) :=
  cartan_top A.group Y

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [CharZero F] [CharZero K]
  [IsAlgClosure F K] in
/-- A linear isomorphism between centralizers is continuous. -/
theorem centralizerEquiv_continuous {A B : DiagramPinned F K} {Y : A.lie} {Z : B.lie}
    (e : centralizerLie A Y ≃ₗ[F] centralizerLie B Z) : Continuous e :=
  cartanEquiv_continuous e

set_option maxHeartbeats 1000000 in
/-- Equal positive masses for matched stabilizers. The comparison maps the
positive part of one stabilizer bijectively onto the other. On a small open
subgroup, cut out by the exponential charts, it is the exponential of a
multiple prime to `p` of the centralizer identification, so the two torus
measures match there; Haar transport then gives the equality on the whole
positive part. -/
theorem mass_eq {A B : DiagramPinned F K} {dg : AmbientHaar A} {dh : AmbientHaar B}
    {X : ToralPoint A.datum K} (hX : ToralRegular X) {X' : ToralPoint B.datum K}
    (hX' : ToralRegular X') {Y : A.lie} {Z : B.lie} (hY : Y ∈ stableToralClass A.pin X)
    (hZ : Z ∈ stableToralClass B.pin X') (mA : OrbitMeasures dg Y) (mB : OrbitMeasures dh Z)
    (e : centralizerLie A Y ≃ₗ[F] centralizerLie B Z) (hmap : mA.dV.map e = mB.dV)
    {m k : ℕ} (hm : ¬ ringChar 𝓀[F] ∣ m) (hk : ¬ ringChar 𝓀[F] ∣ k)
    (f : MulAction.stabilizer (rationalPoints A.group) Y →*
      MulAction.stabilizer (rationalPoints B.group) Z)
    (g : MulAction.stabilizer (rationalPoints B.group) Z →*
      MulAction.stabilizer (rationalPoints A.group) Y)
    (hfc : Continuous f) (hgc : Continuous g) (hgf : ∀ t, g (f t) = t ^ m)
    (hfg : ∀ s, f (g s) = s ^ m) {O : Set (centralizerLie A Y)} (hO : IsOpen O)
    (h0 : (0 : centralizerLie A Y) ∈ O)
    (hexp : ∀ V ∈ O, ∀ t : MulAction.stabilizer (rationalPoints A.group) Y,
      IsLieExponential A.group V.val t.val → IsLieExponential B.group (k • (e V).val) (f t).val) :
    mB.dt (positiveStabilizer B Z) = mA.dt (positiveStabilizer A Y) := by
  classical
  -- Topology of the stabilizers and the centralizers.
  obtain ⟨_, _, _⟩ := stabilizer_top A.group Y
  obtain ⟨_, _, _⟩ := stabilizer_top B.group Z
  obtain ⟨_, _, _, _⟩ := centralizer_top A Y
  obtain ⟨_, _, _, _⟩ := centralizer_top B Z
  have : BorelSpace A.lie := ⟨rfl⟩
  have : BorelSpace B.lie := ⟨rfl⟩
  have heC := centralizerEquiv_continuous e
  have heC' := centralizerEquiv_continuous e.symm
  -- Exponential charts.
  have hregA : LieKernel.Regular A.group Y := (LieKernel.toralReps A X hX).1 Y hY
  have hregB : LieKernel.Regular B.group Z := (LieKernel.toralReps B X' hX').1 Z hZ
  obtain ⟨-, cA₀, hcA⟩ :=
    Langlands.Endoscopy.Weighted.RationalLie.TorusChart.stabilizer_chart hregA
  obtain ⟨-, cB₀, hcB⟩ :=
    Langlands.Endoscopy.Weighted.RationalLie.TorusChart.stabilizer_chart hregB
  let cA : RationalLie.SubgroupExp (centralizerLie A Y)
    (MulAction.stabilizer (rationalPoints A.group) Y) := cA₀
  let cB : RationalLie.SubgroupExp (centralizerLie B Z)
    (MulAction.stabilizer (rationalPoints B.group) Z) := cB₀
  have hcA' : ∀ V ∈ cA.src, IsLieExponential A.group V.val (cA.f V).val := hcA
  have hcB' : ∀ V ∈ cB.src, IsLieExponential B.group V.val (cB.f V).val := hcB
  -- Positive subgroups and the bijection between them.
  obtain ⟨PA, hPA, hPAo, hPAp⟩ := positive_subgroup hX hY
  obtain ⟨PB, hPB, hPBo, hPBp⟩ := positive_subgroup hX' hZ
  have hprime : (ringChar 𝓀[F]).Prime := hPAp.prime
  have hm' : (ringChar 𝓀[F]).Coprime m := (Nat.Prime.coprime_iff_not_dvd hprime).mpr hm
  have hk' : (ringChar 𝓀[F]).Coprime k := (Nat.Prime.coprime_iff_not_dvd hprime).mpr hk
  have hfP : ∀ x ∈ PA, f x ∈ PB := by
    intro x hx
    rw [← SetLike.mem_coe, hPB]
    rw [← SetLike.mem_coe, hPA] at hx
    exact tendsto_pow_map f hfc hx
  have hgQ : ∀ y ∈ PB, g y ∈ PA := by
    intro y hy
    rw [← SetLike.mem_coe, hPA]
    rw [← SetLike.mem_coe, hPB] at hy
    exact tendsto_pow_map g hgc hy
  have bij := bijOn_of_power hPAp hPBp hm' f g hfP hgQ hgf hfg
  have hPAc : IsCompact (PA : Set (MulAction.stabilizer (rationalPoints A.group) Y)) :=
    isCompact_iff_compactSpace.mpr hPAp.compactSpace
  -- Exponential measures.
  obtain ⟨UA, hUAo, h0A, -, hmA⟩ := mA.exponential
  obtain ⟨UB, hUBo, h0B, -, hmB⟩ := mB.exponential
  have hsetA : ∀ W : Set (centralizerLie A Y), W ⊆ cA.src →
      {t : MulAction.stabilizer (rationalPoints A.group) Y |
        ∃ V ∈ W, IsLieExponential A.group V.val t.val} = cA.f '' W := by
    intro W hW
    ext t
    constructor
    · rintro ⟨V, hVW, hVt⟩
      exact ⟨V, hVW, Subtype.ext
        (LieKernel.CartanExponentialProof.lieExponential_unique (hcA' V (hW hVW)) hVt)⟩
    · rintro ⟨V, hVW, rfl⟩
      exact ⟨V, hVW, hcA' V (hW hVW)⟩
  have hsetB : ∀ W : Set (centralizerLie B Z), W ⊆ cB.src →
      {t : MulAction.stabilizer (rationalPoints B.group) Z |
        ∃ V ∈ W, IsLieExponential B.group V.val t.val} = cB.f '' W := by
    intro W hW
    ext t
    constructor
    · rintro ⟨V, hVW, hVt⟩
      exact ⟨V, hVW, Subtype.ext
        (LieKernel.CartanExponentialProof.lieExponential_unique (hcB' V (hW hVW)) hVt)⟩
    · rintro ⟨V, hVW, rfl⟩
      exact ⟨V, hVW, hcB' V (hW hVW)⟩
  -- A small open neighbourhood of zero.
  let OB : Set (centralizerLie B Z) := ((cB.src : Set (centralizerLie B Z)) ∩
    cB.f ⁻¹' (PB : Set (MulAction.stabilizer (rationalPoints B.group) Z))) ∩ UB
  have hOB : IsOpen OB := (cB.cont.isOpen_inter_preimage cB.op hPBo).inter hUBo
  let OA : Set (centralizerLie A Y) := (((cA.src : Set (centralizerLie A Y)) ∩
    cA.f ⁻¹' (PA : Set (MulAction.stabilizer (rationalPoints A.group) Y))) ∩ UA) ∩
      (O ∩ e ⁻¹' OB)
  have hOA : IsOpen OA := ((cA.cont.isOpen_inter_preimage cA.op hPAo).inter hUAo).inter
    (hO.inter (hOB.preimage heC))
  have h0OA : (0 : centralizerLie A Y) ∈ OA := by
    refine ⟨⟨⟨cA.src.zero_mem, ?_⟩, h0A⟩, h0, ?_⟩
    · change cA.f 0 ∈ PA
      rw [cA.zero]
      exact PA.one_mem
    · change e 0 ∈ OB
      rw [e.map_zero]
      refine ⟨⟨cB.src.zero_mem, ?_⟩, h0B⟩
      change cB.f 0 ∈ PB
      rw [cB.zero]
      exact PB.one_mem
  have hWA : IsOpen (cA.f '' OA) :=
    cA.chart.isOpen_image_of_subset_source hOA (fun V hV => hV.1.1.1)
  -- An open subgroup inside the image of that neighbourhood.
  have := hPAp.compactSpace
  have := hPAp.totallyDisconnectedSpace
  obtain ⟨Hn, hHn⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := PA) (U := Subtype.val ⁻¹' (cA.f '' OA)) (hWA.preimage continuous_subtype_val)
    ⟨0, h0OA, cA.zero⟩
  let U : OpenSubgroup (MulAction.stabilizer (rationalPoints A.group) Y) :=
    ⟨Hn.toSubgroup.map PA.subtype, hPAo.isOpenMap_subtype_val _ Hn.toOpenSubgroup.isOpen⟩
  have hUsub : (U : Set (MulAction.stabilizer (rationalPoints A.group) Y)) ⊆ cA.f '' OA := by
    rintro _ ⟨x, hx, rfl⟩
    exact hHn hx
  have hUPA : (U : Set (MulAction.stabilizer (rationalPoints A.group) Y)) ⊆ PA := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  -- Its logarithm.
  let L := chartPreimage cA U.toSubgroup
  have hLO : (L : Set (centralizerLie A Y)) ⊆ OA := by
    rintro V ⟨hVs, hVU⟩
    obtain ⟨V', hV'O, hV'⟩ := hUsub hVU
    rw [← cA.inj hV'O.1.1.1 hVs hV']
    exact hV'O
  have hLimg : cA.f '' (L : Set (centralizerLie A Y)) = U := by
    ext u
    constructor
    · rintro ⟨V, ⟨-, hVU⟩, rfl⟩
      exact hVU
    · intro hu
      obtain ⟨V, hVO, hV⟩ := hUsub hu
      exact ⟨V, ⟨hVO.1.1.1, show cA.f V ∈ U from hV ▸ hu⟩, hV⟩
  have hLo : IsOpen (L : Set (centralizerLie A Y)) :=
    cA.cont.isOpen_inter_preimage cA.op U.isOpen
  have hA1 : mA.dt (U : Set (MulAction.stabilizer (rationalPoints A.group) Y)) =
      mA.dV (L : Set (centralizerLie A Y)) := by
    rw [← hLimg, ← hsetA _ (fun V hV => (hLO hV).1.1.1)]
    exact (hmA _ (fun V hV => (hLO hV).1.2) hLo L.zero_mem).symm
  -- The corresponding subgroup on the other side.
  let LB := L.map e.toLinearMap.toAddMonoidHom
  have hLBe : (LB : Set (centralizerLie B Z)) = e '' (L : Set (centralizerLie A Y)) :=
    AddSubgroup.coe_map _ _
  have hLBO : (LB : Set (centralizerLie B Z)) ⊆ OB := by
    rw [hLBe]
    rintro _ ⟨V, hV, rfl⟩
    exact (hLO hV).2.2
  have hLBo : IsOpen (LB : Set (centralizerLie B Z)) := by
    rw [hLBe, show ⇑e '' (L : Set (centralizerLie A Y)) = e.symm ⁻¹' L from
      e.toEquiv.image_eq_preimage_symm _]
    exact hLo.preimage heC'
  let UB' := chartImage cB LB (fun W hW => (hLBO hW).1.1)
  have hUB'o : IsOpen (UB' : Set (MulAction.stabilizer (rationalPoints B.group) Z)) :=
    cB.chart.isOpen_image_of_subset_source hLBo (fun W hW => (hLBO hW).1.1)
  have hUB'P : UB' ≤ PB := by
    rintro _ ⟨W, hW, rfl⟩
    exact (hLBO hW).1.2
  have hUB'p : IsProPSubgroup (ringChar 𝓀[F]) UB' :=
    hPBp.of_isClosed_le hUB'P (Subgroup.isClosed_of_isOpen _ hUB'o)
  have hpow := Langlands.Ngo.Nonstandard.proPPower UB' (ringChar 𝓀[F]) k hUB'p hk'
  have key : ∀ V ∈ (L : Set (centralizerLie A Y)), f (cA.f V) = cB.f (e V) ^ k := by
    intro V hV
    have heV : e V ∈ cB.src := (hLO hV).2.2.1.1
    have h1 := hexp V (hLO hV).2.1 (cA.f V) (hcA' V (hLO hV).1.1.1)
    have h2 := hcB' _ (cB.src.nsmul_mem heV k)
    rw [← chart_nsmul cB heV k]
    exact Subtype.ext (LieKernel.CartanExponentialProof.lieExponential_unique h1 h2)
  have hfU : f '' (U : Set (MulAction.stabilizer (rationalPoints A.group) Y)) = UB' := by
    rw [← hLimg, Set.image_image]
    have h : (fun V => f (cA.f V)) '' (L : Set (centralizerLie A Y)) =
        (fun s => s ^ k) '' (UB' : Set (MulAction.stabilizer (rationalPoints B.group) Z)) := by
      change _ = (fun s => s ^ k) '' (cB.f '' (LB : Set (centralizerLie B Z)))
      rw [hLBe, Set.image_image, Set.image_image]
      exact Set.image_congr key
    rw [h]
    exact hpow.image_eq
  have hisoU : Langlands.Ngo.Nonstandard.IsCompactOpenIso f U :=
    ⟨hfc, hPAc.of_isClosed_subset U.isClosed hUPA, bij.injOn.mono hUPA, by rw [hfU]; exact hUB'o⟩
  have hB1 : mB.dt (f '' (U : Set (MulAction.stabilizer (rationalPoints A.group) Y))) =
      mB.dV (LB : Set (centralizerLie B Z)) := by
    rw [hfU]
    change mB.dt (cB.f '' (LB : Set (centralizerLie B Z))) = _
    rw [← hsetB _ (fun W hW => (hLBO hW).1.1)]
    exact (hmB _ (fun W hW => (hLBO hW).2) hLBo LB.zero_mem).symm
  have hV : mB.dV (LB : Set (centralizerLie B Z)) = mA.dV (L : Set (centralizerLie A Y)) := by
    rw [← hmap, Measure.map_apply heC.measurable hLBo.measurableSet, hLBe,
      Set.preimage_image_eq _ e.injective]
  have hmatch : Langlands.Ngo.Nonstandard.MatchesHaar f mA.dt mB.dt :=
    ⟨mA.haar, mB.haar, U, hisoU, by rw [hA1, hB1, hV]⟩
  -- Transport to the whole positive part.
  let PAo : OpenSubgroup (MulAction.stabilizer (rationalPoints A.group) Y) := ⟨PA, hPAo⟩
  have hisoP : Langlands.Ngo.Nonstandard.IsCompactOpenIso f PAo :=
    ⟨hfc, hPAc, bij.injOn, by
      change IsOpen (f '' (PA : Set (MulAction.stabilizer (rationalPoints A.group) Y)))
      rw [bij.image_eq]
      exact hPBo⟩
  have h := hmatch.image_eq hisoP (s := (PA : Set _)) subset_rfl
  rw [bij.image_eq] at h
  rw [← hPA, ← hPB]
  exact h.symm

end Mass

end CentralizerMass

open CentralizerMass in
/-- The stabilizer comparison gives the equality of positive masses. -/
theorem matchedMassReduction : MatchedMassReductionStatement := by
  intro hIso n
  obtain ⟨N, hN⟩ := hIso n
  refine ⟨N, ?_⟩
  intro F K _ _ _ _ _ _ _ _ _ A B T hA hB hp hb dg dh X hX D E hDE i k
  obtain ⟨e, hid, hmap⟩ := hDE i k
  obtain ⟨m, l, f, g, hm, hl, hfc, hgc, hgf, hfg, O, hO, h0, hexp⟩ :=
    hN T hA hB hp hb X hX (D.point i) (E.point k) (D.reps.mem i) (E.reps.mem k) e hid
  exact mass_eq hX ((T.toLeviTriple.toralRegular_lieMap_iff X).mp hX) (D.reps.mem i)
    (E.reps.mem k) (D.measures i) (E.measures k) e hmap hm hl f g hfc hgc hgf hfg hO h0 hexp

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization
