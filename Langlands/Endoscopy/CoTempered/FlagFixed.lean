import Langlands.Endoscopy.CoTempered.FlagMarked
import Langlands.GroupScheme.Rational.CharacterRestrictionInjective
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof

/-! # Signed characters and the fixed ray of the sorted flag -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

universe v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ}
  {labels : Fin N → Coordinate b k} {s t : Fin N → ℤ}
  {ρ : MatrixRepresentation G (Fin N)}

open BlockOrders
universe w

open Reversal
variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}

namespace FlagTorus
variable (B : FlagTorus a j labels ρ)

/-- The block axes span the split component up to finite index. -/
def FullAxes : Prop :=
  ∀ y : cocharacterLattice A, ∃ n : ℤ, n ≠ 0 ∧
    n • y ∈ Submodule.span ℤ (Set.range B.axis)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [Smooth G.X.hom] in
theorem detects (full : B.FullAxes) (hM : IsConnectedReductive M)
    {χ ψ : rationalCharacters M}
    (test : ∀ i, latticePairing A (rationalCharacters.equivCharacterLattice A
        (characterRestrict a χ)) (B.axis i) =
      latticePairing A (rationalCharacters.equivCharacterLattice A
        (characterRestrict a ψ)) (B.axis i)) : χ = ψ := by
  apply characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hM B.split
  apply (rationalCharacters.equivCharacterLattice A).injective
  apply B.split.1.isSplitSubtorus.1.isPerfPair_latticePairing.bijective_left.injective
  generalize latticePairing A (rationalCharacters.equivCharacterLattice A
    (characterRestrict a χ)) = l at test ⊢
  generalize latticePairing A (rationalCharacters.equivCharacterLattice A
    (characterRestrict a ψ)) = r at test ⊢
  have hs : Submodule.span ℤ (Set.range B.axis) ≤ LinearMap.ker (l - r) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (test i))
  ext y
  obtain ⟨n,hn,hy⟩ := full y
  have eq := LinearMap.mem_ker.mp (hs hy)
  rw [LinearMap.sub_apply, sub_eq_zero, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul] at eq
  exact mul_left_cancel₀ hn eq
end FlagTorus

namespace FlagSeries
attribute [local instance] affine monoSplit monoFactor
variable {X : FlagSeries.{u,v} G b k} {r : X.Reflection}
  {D : Coordinates.{u,v,w} X labels s ρ}

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom] in
theorem Coordinates.Reverses.signed (h : D.Reverses r) (full : D.torus.FullAxes) :
    r.characters = axes X.δ := by
  funext d
  apply D.torus.detects full X.r.isCompatible.levi.isConnectedReductive
  intro i
  have hm := h.powers d
  cases i with
  | inr i =>
    have hi := hm (.inr i)
    cases d <;> simpa [axes, map_neg, D.powers] using hi
  | inl i =>
    have hi := hm (.inl i.rev)
    have rev (j : Fin b.val) : i.rev = j ↔ i = j.rev := by
      constructor <;> intro he <;> subst_vars <;> simp
    cases d <;> simp [axes, map_neg, D.powers, rev, h.degree] at hi ⊢ <;> omega

namespace Reflection
variable (r : X.Reflection) (C : FlagCompact G) (sign : r.characters = axes X.δ)

local notation "L" => X.series C
local notation "R" => (r.target C).series C
local notation "w₀" => X.lift X C r.g r.i r.hi

omit [Smooth G.X.hom] in
include sign in
theorem orders (x : parabolicLeviPointSubgroup X.p X.l) :
    (Valuations.orders X.r r.characters x).toAdd = axes (Valuations.orders X.r X.δ x).toAdd := by
  rw [sign]
  funext i
  cases i with
  | inr i => rfl
  | inl i =>
    exact map_neg (rationalCharacterValuation X.M ((parabolicLeviPointHomeomorph X.r).symm x)).toAdd
      (X.δ (.inl i.rev))

private theorem reverse_sum (p : Parameters b k) (m : Index b k → ℤ) :
    ∑ i, p i * ((axes m i : ℤ) : ℂ) = ∑ i, axes p i * (m i : ℂ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  congr 1
  simp only [axes, Sum.elim_inl, Int.cast_neg, mul_neg, neg_mul]
  let f : Fin b.val ≃ Fin b.val := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  simpa [f] using (Equiv.sum_comp f (fun i => -(p (.inl i) * (m (.inl i.rev) : ℂ)))).symm

include sign in
theorem twist (p : Parameters b k) (x : (L).D.M) : ((R).χ p).val x = ((L).χ (axes p)).val x := by
  apply Units.ext
  change (((FlagCompact.series X.r C r.characters (r.target C).π).χ p).val x : ℂ) =
    (((FlagCompact.series X.r C X.δ X.π).χ (axes p)).val x : ℂ)
  rw [FlagCompact.series_twist, FlagCompact.series_twist, r.orders sign, reverse_sum]

theorem flip (e : Fin k → ℝ) (s z : ℂ) :
    axes (radial (exponents b e s) z) = radial (exponents b e (-s)) z := by
  funext i
  cases i <;> simp [axes, radial, exponents]
  ring

include sign in
theorem fixed (e : Fin k → ℝ) : (L).FixedRay (w₀) (exponents b e 0) := by
  intro z x
  let p := radial (exponents b e 0) z
  have h := congrArg (fun a : ((L).translate (w₀)).NormChart => (a.χ p).val x) (r.chart_eq C)
  have hp : axes p = p := by simpa only [neg_zero] using flip (b := b) e 0 z
  exact h.symm.trans ((r.twist C sign p x).trans (by rw [hp]))

include sign in
theorem kernel : commonNormKernel (L).ν ≤ commonNormKernel (R).ν := by
  intro x hx
  have ho := (Valuations.rational X.r X.δ).trivial x hx
  have hz : (Valuations.orders X.r X.δ x).toAdd = 0 :=
    congrArg Multiplicative.toAdd ho
  have ht : (Valuations.orders X.r r.characters x).toAdd = 0 := by
    rw [r.orders sign, hz]
    funext i
    cases i <;> simp [axes]
  apply (mem_commonNormKernel _ x).mpr
  intro j
  exact (fieldNormUnits_eq_one_iff F _).mpr (congrFun ht (finSumFinEquiv.symm j))

include sign in
theorem include_twist (p : Parameters b k) :
    NormList.includeChar (r.kernel C sign) ((R).χ p) = (L).χ (axes p) :=
  Subtype.ext (ContinuousMonoidHom.ext (r.twist C sign p))

/-- Read the very same regular functions and compact mass on the other
column, using the common norm kernel. -/
def scale (sign : r.characters = axes X.δ) (u : Scale X C) : Scale (r.target C) C where
  mass := u.mass
  nonzero := u.nonzero
  num := NormList.pull (r.kernel C sign) u.num
  den := NormList.pull (r.kernel C sign) u.den
  regular := by
    obtain ⟨p,hp⟩ := u.regular
    refine ⟨axes p, ?_⟩
    have h := congrArg u.den.val (r.include_twist C sign (axes p))
    rw [axes_axes] at h
    exact h.trans_ne hp

include sign in
theorem scale_ray (e : Fin k → ℝ) (z : ℂ) (u : Scale X C) :
    let p := radial (exponents b e 0) z
    (r.scale C sign u).num.val ((R).χ p) = u.num.val ((L).χ p) ∧
      (r.scale C sign u).den.val ((R).χ p) = u.den.val ((L).χ p) := by
  let p := radial (exponents b e 0) z
  have h : NormList.includeChar (r.kernel C sign) ((R).χ p) = (L).χ p := by
    rw [r.include_twist C sign]
    simp only [p, flip, neg_zero]
  exact ⟨congrArg u.num.val h, congrArg u.den.val h⟩

end Reflection
end FlagSeries

namespace FlagTorus.Frame.Rectangle
universe z
variable {X : StarFactors.{z}}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

local notation "Q₂" => FlagRanks.Pair.sorted labels e pos inj
local notation "m₀" => exponents X.b e 0
local notation "P₂" => (D.node hG π (Q₂).source).series C
local notation "w₂" => D.reflect hG π (Q₂).source

theorem fixedRay (full : B.FullAxes) :
    H.diagram.P₂.FixedRay H.diagram.w₂ (m₀) :=
  (w₂).fixed C ((Frame.reverses H.sorted).signed full) e

/-- Use the same rational reordering scale on the two columns. -/
def withReordering (full : B.FullAxes) : Rectangle.{u,v,w} D hG π C e pos inj :=
  { H with reorder' := (w₂).scale C ((Frame.reverses H.sorted).signed full) H.reorder }

theorem common_scales (full : B.FullAxes)
    (hn : ∃ z, H.reorder.den.val ((P₂).χ (radial m₀ z)) ≠ 0) :
    (H.withReordering full).ReorderScales (X := X) := by
  have h := fun z => (w₂).scale_ray C ((Frame.reverses H.sorted).signed full) e z H.reorder
  refine ⟨rfl, hn, ?_, ?_⟩
  · obtain ⟨z,hz⟩ := hn
    exact ⟨z, (h z).2.trans_ne hz⟩
  · intro z
    exact congrArg₂ (· * ·) (h z).1 (h z).2.symm

end FlagTorus.Frame.Rectangle
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
