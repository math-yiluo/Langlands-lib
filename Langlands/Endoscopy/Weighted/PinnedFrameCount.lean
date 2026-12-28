import Langlands.Endoscopy.Weighted.PinnedFrameFamily

/-! # Rational centralizer divisors in the full and restricted family -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget
open Langlands.Geometry.Building TwistedConjugacy MatchingFibresCount
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular) (hp : D.HasPinning)
  (row : W.Row j) (hn : D.HasRootNorms)
local notation "γ₀" => W.point (P.L.q j.val)
local notation "Δ₀" => C.O.diagramLocus (W.point (P.L.q j.val))
local notation "ι₀" => twistRationalMap F D.G
open scoped GeometricLie

namespace CompactFamily
variable {W j hp} {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  (K : W.CompactFamily j hp I x Q)
local notation "V₀" => K.pairs
local notation "A₀" => K.parameter
local notation "T₀" => K.parameter.residual.twist
local notation "B₀" => space T

/-- All pairs over the given rational point, up to rational Levi conjugacy. -/
abbrev allFibre (y : Δ₀) :=
  {q : (V₀).Pairs // (B₀).IsConjugate (ι₀).range y.val ((V₀).phi q)}

/-- Restriction to twists admitting an integral representative. -/
abbrev fibre (y : Δ₀) := {q : (V₀).Pairs // (V₀).survives q.val.1 ∧
  (B₀).IsConjugate (ι₀).range y.val ((V₀).phi q)}

def twistIndex (y : Δ₀) : (V₀).Y := (Classical.choose (K.covers y)).val.1

theorem twistIndex_eq (y : Δ₀) (p : K.allFibre y) : K.twistIndex y = p.val.val.1 :=
  (V₀).same_twist (isConjugate_trans _ (isConjugate_symm _ p.property)
    (Classical.choose_spec (K.covers y)))

/-- Survival is independent of the pair over the rational point. -/
theorem retained_iff (y : Δ₀) : Nonempty (K.fibre y) ↔ (V₀).survives (K.twistIndex y) := by
  constructor
  · rintro ⟨⟨p, hs, hc⟩⟩
    rw [K.twistIndex_eq y ⟨p, hc⟩]
    exact hs
  · exact fun hs => ⟨⟨_, hs, Classical.choose_spec (K.covers y)⟩⟩

include row in
theorem discarded (y : Δ₀) (h : IsEmpty (K.fibre y)) :
    ∀ g, P.R.space.conj g (W.rowEquiv j hp row y).val ∉ P.R.coset := by
  intro g hg
  obtain ⟨p, he⟩ := K.covers y
  exact h.false ⟨p, K.support_of_conjugate row y p he ⟨g, hg⟩, he⟩

private theorem centralizer (y : Δ₀) :
    P.L.P.centralizer (W.leviPoint j hp y) =
      (((B₀).centralizer y.val).comap ι₀).map J.group.toMulEquiv.toMonoidHom := by
  let M := (W.frames hp).model
  ext a
  obtain ⟨g, rfl⟩ := J.group.surjective a
  rw [Subgroup.mem_map_equiv, Subgroup.mem_comap]
  have he : J.group.toMulEquiv.symm (J.group g) = g := J.group.toMulEquiv.symm_apply_apply g
  rw [he]
  change P.L.P.conj (M.f g) (W.leviPoint j hp y) = W.leviPoint j hp y ↔
    (B₀).conj (ι₀ g) y.val = y.val
  rw [← (LeviRealization.geometric_injective M).eq_iff, M.geometric_conj]
  have hy : (W.frames hp).diagram.coordinates.geometric (W.leviPoint j hp y) = y.val :=
    (W.leviPoint_spec j hp y).1
  rw [hy]

include row in
/-- The original component divisor can be calculated at any member of the
fibre, using the neutral group at its twist. -/
theorem index_at (y : Δ₀) (p : K.allFibre y) :
    W.diagramIndex j hp y = ((V₀).connected p.val).relIndex
      ((B₀).centralizer ((V₀).phi p.val) ⊓ (ι₀).range) := by
  obtain ⟨S, hS, hs⟩ := row.neutral _ (W.leviPoint_spec j hp y).2
  rw [(W.leviPoint_spec j hp y).1] at hS
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := p.property
  have hc : (B₀).centralizer ((B₀).left ((A₀).E.exp K.log.Z₀) (T₀).base) ≤ (T₀).I := by
    rw [(A₀).product]
    exact (A₀).centralizer
  have hr : HasAllRoots (MulAction.stabilizer _ K.log.Z₀ ⊓ (T₀).N) := by
    rw [(A₀).stabilizer]
    exact (A₀).torus.2.2
  let N := (T₀).N.map (MulAut.conj ((V₀).t p.val.val.1)).toMonoidHom
  have hmap : S.map (MulAut.conj (ι₀ g)⁻¹).toMonoidHom = (B₀).centralizer ((V₀).phi p.val) ⊓ N :=
    (geometricTwistCentralizer_pair (B₀) (T₀).base (T₀).I (T₀).N (A₀).E.exp (A₀).E.domain
      K.log.Z₀ (DiagramTorusComponents.N_le_centralizer (T₀))
      (HyperspecialMatching.relIndex_ne_zero D.redG (T₀)) (A₀).E.stable (A₀).E.conjugate
      (A₀).E.injective (A₀).domain hc hr _ _ ((V₀).lie.1 _ p.val.property)).2.2 y.val _ hg S hS
  have he : ((B₀).centralizer y.val).map (MulAut.conj (ι₀ g)⁻¹).toMonoidHom =
      (B₀).centralizer ((V₀).phi p.val) := by rw [← hg, geometricTwist_centralizer_conj]
  have transport (H : Subgroup (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F)))) :
      (H.comap ι₀).map (MulAut.conj g⁻¹).toMonoidHom =
        (H.map (MulAut.conj (ι₀ g)⁻¹).toMonoidHom).comap ι₀ := by
    ext z
    rw [geometricTwist_mem_map_conj_iff, Subgroup.mem_comap, Subgroup.mem_comap,
      geometricTwist_mem_map_conj_iff, inv_inv, inv_inv, map_mul, map_mul, map_inv]
  dsimp only [diagramIndex]
  rw [hs, centralizer, Subgroup.relIndex_map_map_of_injective _ _
    (show Function.Injective J.group.toMulEquiv.toMonoidHom from J.group.injective)]
  rw [← Subgroup.relIndex_map_map_of_injective (S.comap ι₀)
    (((B₀).centralizer y.val).comap ι₀)
    (show Function.Injective (MulAut.conj g⁻¹).toMonoidHom from (MulAut.conj g⁻¹).injective),
    transport, transport, hmap, he,
    ← Subgroup.relIndex_map_map_of_injective _ _ (HyperspecialMatching.rational_map D.redG).1]
  change _ = ((B₀).centralizer ((V₀).phi p.val) ⊓ (N.comap ι₀).map ι₀).relIndex _
  simp only [Subgroup.map_comap_eq, inf_comm, inf_left_comm]

include row hn in
/-- Count at the given point, including a possible empty restricted fibre. -/
theorem count (y : Δ₀) :
    let m := W.diagramIndex j hp y
    let i := K.twistIndex y
    let h := Nat.card {k // (V₀).survives k}
    m ≠ 0 ∧ Nat.card (K.allFibre y) * m = ((V₀).neutral i).relIndex ((V₀).large i) ∧
    ((IsEmpty (K.fibre y) ∧ ∀ g, P.R.space.conj g (W.rowEquiv j hp row y).val ∉ P.R.coset) ∨
      ((V₀).survives i ∧ Nat.card (K.fibre y) * m = h ∧ Nat.card (K.fibre y) = h / m)) := by
  obtain ⟨q, hq⟩ := K.covers y
  let p : K.allFibre y := ⟨q, hq⟩
  dsimp only
  rw [K.twistIndex_eq y p]
  have he (q : (V₀).Pairs) : (B₀).IsConjugate (ι₀).range y.val ((V₀).phi q) ↔
      (B₀).IsConjugate (ι₀).range ((V₀).phi p.val) ((V₀).phi q) :=
    ⟨isConjugate_trans _ (isConjugate_symm _ p.property), isConjugate_trans _ p.property⟩
  have e₁ := Nat.card_congr (Equiv.subtypeEquivRight he)
  have e₂ := Nat.card_congr (Equiv.subtypeEquivRight fun q : (V₀).Pairs =>
    and_congr (Iff.rfl : (V₀).survives q.val.1 ↔ _) (he q))
  have hcount := (V₀).count (D.bounds_of_norms T hn).1 p.val
  have hfull := (congrArg₂ (· * ·) e₁ (K.index_at row y p)).trans hcount.1
  have hm : W.diagramIndex j hp y ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hfull
    exact (V₀).index_ne_zero p.val.val.1 hfull.symm
  refine ⟨hm, hfull, ?_⟩
  by_cases hs : (V₀).survives p.val.val.1
  · have h := (congrArg₂ (· * ·) e₂ (K.index_at row y p)).trans (hcount.2 hs)
    exact .inr ⟨hs, h, (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hm) h.symm).symm⟩
  · have hi := K.retained_iff y
    rw [K.twistIndex_eq y p] at hi
    have h := not_nonempty_iff.mp (mt hi.mp hs)
    exact .inl ⟨h, K.discarded row y h⟩

end CompactFamily
end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
