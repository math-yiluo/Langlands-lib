import Langlands.Endoscopy.Tempered.RationalHeredityStatement
import Langlands.Endoscopy.Tempered.BruhatGeometryProof
import Langlands.GroupScheme.Rational.RationalBruhatProof
import Langlands.GroupScheme.Rational.ParabolicDoubleCosetFiniteness
import Langlands.GroupScheme.Rational.RelativeRootSignInclusionsProof
import Langlands.GroupScheme.Rational.RelativeRootNegationProof
import Langlands.GroupScheme.Rational.NestedParabolicFromRootSigns
import Langlands.GroupScheme.Rational.RootSubgroupConjugation
import Langlands.Representation.Exponents.BruhatIdentityExtremesProof
import Langlands.Representation.Aubert.General.RationalPointSecondCountable
import Langlands.Representation.Aubert.General.CorrectedSupportOpenness
import Langlands.BruhatTits.Parabolic.QuotientCompactProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # The rational Bruhat decomposition and the Whittaker stabilizer tests -/
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining GenericIntertwining.RationalWeyl
open Plancherel.DynamicOppositeStandardIntertwining Whittaker HarishChandraSchwartz

universe u

namespace RationalHeredity

section Group

variable {H : Type u} [Group H] {P V U : Subgroup H} {w : H}

private theorem absorb (h : V ≤ movedRadical U w) (x : P × V) :
    openCellMap x * w ∈ Set.range (cellMap P U w) := by
  let a := (x.2.val)⁻¹
  have ha := h (V.inv_mem x.2.property)
  refine ⟨(x.1, ⟨MulAut.conj w⁻¹ a, ha⟩), ?_⟩
  change x.1.val * w * (w⁻¹ * a * (w⁻¹)⁻¹) = x.1.val * a * w
  group

variable [TopologicalSpace H] [IsTopologicalGroup H]

private theorem cell_open (h : V ≤ movedRadical U w)
    (ho : IsOpen (Set.range (openCellMap (P := P) (V := V)))) :
    IsOpen (Set.range (cellMap P U w)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨⟨p,u⟩, rfl⟩
  let f (x : H) := p.val⁻¹ * x * u.val⁻¹ * w⁻¹
  have hf : Continuous f := by unfold f; fun_prop
  have he : f (cellMap P U w (p,u)) ∈ Set.range (openCellMap (P := P) (V := V)) := by
    refine ⟨(1,1), ?_⟩
    simp [openCellMap, f, cellMap, mul_assoc]
  apply Filter.mem_of_superset ((ho.preimage hf).mem_nhds he)
  rintro x ⟨y, hy⟩
  obtain ⟨⟨a,b⟩, hab⟩ := absorb h y
  rw [hy] at hab
  refine ⟨(p * a, b * u), ?_⟩
  change (p.val * a.val) * w * (b.val * u.val) = x
  change a.val * w * b.val = p.val⁻¹ * x * u.val⁻¹ * w⁻¹ * w at hab
  calc
    _ = p.val * (a.val * w * b.val) * u.val := by group
    _ = x := by rw [hab]; group

private theorem in_open_cell (ho : IsOpen (Set.range (cellMap P U w)))
    (hd : DenseRange (openCellMap (P := P) (V := V)))
    (n : H) (hn : V ≤ movedRadical U n) : n ∈ Set.range (cellMap P U w) := by
  have ht := ho.preimage (continuous_id.mul (continuous_const (y := n)))
  have he : w * n⁻¹ * n ∈ Set.range (cellMap P U w) :=
    ⟨(1,1), by simp [cellMap, mul_assoc]⟩
  obtain ⟨y, a, ha⟩ := hd.exists_mem_open ht ⟨w * n⁻¹, he⟩
  obtain ⟨b, hb⟩ := absorb hn y
  change cellMap P U w a = openCellMap y * n at ha
  rw [← hb] at ha
  refine ⟨(b.1⁻¹ * a.1, a.2 * b.2⁻¹), ?_⟩
  change (b.1.val⁻¹ * a.1.val) * w * (a.2.val * b.2.val⁻¹) = n
  calc
    _ = b.1.val⁻¹ * cellMap P U w a * b.2.val⁻¹ := by unfold cellMap; group
    _ = n := by rw [ha]; unfold cellMap; group

end Group

section Algebraic

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
    (ν ζ : cocharacterLattice T) (hν : IsGenericCocharacter i ν)

local notation:max "Y" ρ:max => (CommGroupScheme.groupHom ρ ≫ i)
local notation "pt" => (Over.mk (𝟙 (Spec (CommRingCat.of k))))

include hG hi hν

private theorem minimal_le (hζ : Dominant i ν ζ) :
    Dynamic.parabolic (Y ν) ≤ Dynamic.parabolic (Y ζ) := by
  apply (relativeRootSignInclusions k G hG T i hi ν ζ).1.mpr
  intro α hα hp
  have hpos : α ∈ positiveRelativeRoots i ν := ⟨hα, lt_of_le_of_ne hp (Ne.symm (hν _ hα))⟩
  apply positiveRelativeRoots_induction i ν (P := fun β => 0 ≤ latticePairing T β ζ) (hα := hpos)
  · exact hζ
  · intro β _ b _ hβ hb
    simpa using add_nonneg hβ hb

private theorem cover (hζ : Dominant i ν ζ) :
    BruhatCover (parabolic (Y ζ)) (radical (Y ν)) (parabolic (Y ν))
      (centralizerPoints i) (normalizerPoints i : Set (RationalPoint k G.X)) := by
  have hZ := genericCentralizer k G hG T i hi ν hν
  refine ⟨minimal_le hG i hi ν ζ hν hζ pt, ?_, ?_,
    finite_rationalBruhatDoubleCosets hG i hi ν (rationalBruhat k G hG T i hi ν hν), ?_⟩
  · intro b
    let z := (decomposition (Y ν)).projection b
    have hz : z.val ∈ centralizerPoints i := by
      rw [← torusCentralizer_carrier_base, ← hZ]
      exact z.property
    exact ⟨⟨z.val, hz⟩, ⟨z.val⁻¹ * b.val, (decomposition (Y ν)).projection_inv_mul_mem b⟩,
      (mul_inv_cancel_left _ _).symm⟩
  · intro n hn z
    exact centralizerPoints_le_dynamicParabolic i (CommGroupScheme.groupHom ζ)
      (conj_mem_centralizerPoints i hn z.property)
  · intro x
    obtain ⟨n, hn, p, hp, q, hq, e⟩ := exists_bruhat_factorization hG hi ν hZ x
    exact ⟨n, hn, DoubleCoset.eq.mpr ⟨p,hp,q,hq,e⟩⟩

private theorem opposite_inclusions (n : normalizerPoints i)
    (hn : Dominant i ν (associatedOppositeCocharacter i n ζ)) :
    oppositeRadical (Y ζ) ≤ movedRadical (radical (Y ν)) n.val ∧
      movedRadical (radical (Y ν)) n.val ≤ oppositeParabolic (Y ζ) := by
  have hp := minimal_le hG i hi ν _ hν hn
  have hu := Dynamic.unipotent_le_of_parabolic_le_of_rootSigns relativeRootSignInclusions
    relativeRootNegation hG T i hi ν _ hp
  rw [← parabolic_oppositeCocharacter_comap_innerIso] at hp
  rw [← unipotent_oppositeCocharacter_comap_innerIso] at hu
  constructor
  · intro x hx
    apply hu pt
    change (n.val⁻¹ * x * (n.val⁻¹)⁻¹) ≫ (G.innerIso n.val).hom.hom.hom ∈
      (Dynamic.unipotent (Dynamic.oppositeCocharacter (Y ζ))).carrier pt
    rw [comp_innerIso_hom, constantPoint_self]
    simpa [mul_assoc] using! hx
  · intro x hx
    have hy := hp pt ((decomposition (Y ν)).unipotent_le hx)
    change (n.val⁻¹ * x * (n.val⁻¹)⁻¹) ≫ (G.innerIso n.val).hom.hom.hom ∈
      (Dynamic.parabolic (Dynamic.oppositeCocharacter (Y ζ))).carrier pt at hy
    rw [comp_innerIso_hom, constantPoint_self] at hy
    simpa [mul_assoc] using! hy

omit hν hG in
private theorem bad_root (χ : radical (Y ν) →* ℂˣ) (hc : Nondegenerate i ν χ)
    (n : normalizerPoints i) (hn : ¬ Dominant i ν (associatedOppositeCocharacter i n ζ)) :
    ∃ u : radical (Y ν), χ u ≠ 1 ∧ n.val * u.val * n.val⁻¹ ∈ radical (Y ζ) := by
  let _ := hi.isSplitSubtorus.mono
  unfold Dominant at hn
  push Not at hn
  obtain ⟨α, hα, hpos⟩ := hn
  rw [latticePairing_associatedOppositeCocharacter, neg_neg_iff_pos] at hpos
  obtain ⟨u, hu, hχ⟩ := hc α hα
  refine ⟨u, hχ, RelativeRoot.subgroup_le_dynamicUnipotent i ζ hpos pt ?_⟩
  simpa only [constantPoint_self] using RelativeRoot.normalizer_conj_mem i α n hu

end Algebraic

private theorem intersection {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffine G.X.left] (c : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    {x : RationalPoint k G.X} (hx : x ∈ parabolic c) (hy : x ∈ oppositeParabolic c) :
    x ∈ levi c := by
  let d := oppositeDecomposition c
  let m := d.projection ⟨x, hy⟩
  have h : m.val⁻¹ * x = 1 := Dynamic.eq_one_of_mem_opposite_unipotent_of_mem_parabolic c
    (d.projection_inv_mul_mem ⟨x,hy⟩)
    ((parabolic c).mul_mem ((parabolic c).inv_mem ((decomposition c).levi_le m.property)) hx)
  exact inv_mul_eq_one.mp h ▸ m.property

section Stabilizer

variable {H : Type u} [Group H] {P U M N : Subgroup H}
    (d : Aubert.General.IsSemidirectDecomposition P M N) (w : H)

private theorem stabilizer (χ : U →* ℂˣ)
    (h : ∀ x : H, x ∈ P → x ∈ movedRadical U w → x ∈ M)
    (p : P) (u : U) (he : p.val * w = w * u.val) :
    ∃ hm : d.projection p ∈ part M U w,
      (χ.comp (back M U w)) ⟨d.projection p, hm⟩ = χ u := by
  have he' : MulAut.conj w⁻¹ p.val = u.val := by
    change w⁻¹ * p.val * (w⁻¹)⁻¹ = _
    rw [inv_inv, mul_assoc, he, inv_mul_cancel_left]
  have hu : p.val ∈ movedRadical U w := show MulAut.conj w⁻¹ p.val ∈ U from he'.symm ▸ u.property
  let m : M := ⟨p.val, h _ p.property hu⟩
  have hp : d.projection p = m := d.projection_levi m
  rw [hp]
  exact ⟨hu, congrArg χ (Subtype.ext he' : back M U w ⟨m,hu⟩ = u)⟩

private theorem reaches (m : part M U w) :
    ∃ (p : P) (u : U), p.val * w = w * u.val ∧ d.projection p = m.val := by
  refine ⟨⟨m.val.val, d.levi_le m.val.property⟩, back M U w m, ?_, d.projection_levi m.val⟩
  change m.val.val * w = w * (w⁻¹ * m.val.val * (w⁻¹)⁻¹)
  group

end Stabilizer

end RationalHeredity

open RationalHeredity

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem rationalHeredity : RationalHeredityStatement.{u} := by
  intro k _ _ _ _ G hG T i hi ν ζ w
  let _ := hG.isAffineHom
  let _ := hG.smooth
  let _ : TotallyDisconnectedSpace (RationalPoint k G.X) :=
    rationalPoint_totallyDisconnectedSpace_of_localField k G.X
  let _ : SecondCountableTopology (RationalPoint k G.X) :=
    Aubert.General.RationalPointFamily.reductiveRationalPoint_secondCountable k G hG
  let _ : SigmaCompactSpace (RationalPoint k G.X) := sigmaCompactSpace_of_locallyCompact_secondCountable
  let c := CommGroupScheme.groupHom ζ ≫ i
  let c₀ := CommGroupScheme.groupHom ν ≫ i
  let D := datum c
  let U := radical c₀
  dsimp only
  intro hν hζ hw χ hχ hc
  have hp := Aubert.General.isClosed_dynamic_parabolic k G c
  have hu := radical_isClosed c₀
  have hl := compact_containment hG c₀
  refine ⟨hp, hu, ?_, hl, hχ, ?_⟩
  · let _ : CompactSpace (Langlands.Induction.LeftQuotient D.P) :=
      (BruhatTits.dynamicParabolicQuotientCompact k G hG c).2
    obtain ⟨C, -, hC, h⟩ :=
      Aubert.General.CorrectedFiltration.exists_compact_representatives_of_compact_quotient
        D.P ⊤ le_top isClosed_univ
    refine ⟨C, hC, fun x => ?_⟩
    obtain ⟨p, hp, y, hy, he⟩ := h x trivial
    exact ⟨⟨p,hp⟩,y,hy,he.symm⟩
  obtain ⟨hopp, hin⟩ := opposite_inclusions hG i hi ν ζ hν w hw
  have ho : IsOpen (Set.range (cellMap D.P U w.val)) := cell_open hopp
    (isOpenEmbedding_openCellMap_rationalPoint k G c).isOpen_range
  refine (bruhatGeometry D U (parabolic c₀) (centralizerPoints i) (normalizerPoints i)
    w.val hp hu (cover hG i hi ν ζ hν hζ) ho).2 χ _ _ hl
    (stabilizer D.split w.val χ (fun _ hx hy => intersection c hx (hin hy)))
    (reaches D.split w.val) ?_
  intro x hx hbad
  let n : normalizerPoints i := ⟨x,hx⟩
  apply bad_root i hi ν ζ χ hc n
  intro hn
  exact hbad (in_open_cell ho
    (Aubert.General.RepresentedParabolic.dense_range_dynamicOpenCellMap hG c)
    x (opposite_inclusions hG i hi ν ζ hν n hn).1)

end Langlands.Endoscopy.Tempered
