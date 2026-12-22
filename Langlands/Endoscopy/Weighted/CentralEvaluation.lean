import Langlands.Endoscopy.Weighted.AuxiliarySupport

/-! # Central translation of an ordinary unit evaluation -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

universe a b e t l d s h m r

variable {A : Tests.{a,b}} {R : Ordinary A} [TopologicalSpace R.X]

/-- Translation by a fixed group element on the twisted space. -/
def leftHomeomorph (h : R.space.IsTopological) (z : R.G) : R.X ≃ₜ R.X where
  toFun := R.space.left z
  invFun := R.space.left z⁻¹
  left_inv x := by rw [← R.space.mul_left, inv_mul_cancel, R.space.one_left]
  right_inv x := by rw [← R.space.mul_left, mul_inv_cancel, R.space.one_left]
  continuous_toFun := h.continuous_left.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := h.continuous_left.comp (continuous_const.prodMk continuous_id)

omit [TopologicalSpace R.X] in
theorem central_left_conj {z : R.G} (hz : z ∈ Subgroup.center R.G) (g : R.G) (δ : R.X) :
    R.space.conj g (R.space.left z δ) = R.space.left z (R.space.conj g δ) := by
  rw [TwistedSpace.conj, ← R.space.mul_left, Subgroup.mem_center_iff.mp hz g⁻¹,
    R.space.mul_left, R.space.commute, TwistedSpace.conj]

/-- The ordinary form is covariant for a pair of distributions and a
left translation. Only locally constant compactly supported tests occur. -/
def LeftCovariant (R : Ordinary A) [TopologicalSpace R.X] (z : R.G)
    (σ τ : Module.Dual ℂ A.Q) : Prop :=
  ∀ f : R.X → ℂ, IsLocallyConstant f → HasCompactSupport f →
    R.J R.measure.μ f τ = R.J R.measure.μ (f ∘ R.space.left z) σ

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Translate the point, keeping the centralizer, the Haar frames,
the quotient measures and the weighted integrand data. -/
theorem IsUnitEvaluation.central {σ τ : Module.Dual ℂ A.Q}
    {δ : R.X} {H : Subgroup R.G} {x : ℂ} (h : IsUnitEvaluation.{a,b,e,t,l} F R σ δ H x)
    (ht : R.space.IsTopological) {z : R.G} (hz : z ∈ Subgroup.center R.G)
    (hc : LeftCovariant R z σ τ) :
    ∃ y, IsUnitEvaluation.{a,b,e,t,l} F R τ (R.space.left z δ) H y := by
  obtain ⟨U, hK, ho, L, gL, mL, fL, s, hH, mH, bH, mQ, bQ, dg, dh, dh', iH, iH', ν, ν',
    C, ω, hω, V, nV, iV, fV, Φ, a, height, hv, hν, hν', hopen, hcomp, hvol, hJ, -⟩ := h
  have hH' : H ≤ R.space.centralizer (R.space.left z δ) := by
    intro g hg
    change R.space.conj g (R.space.left z δ) = _
    rw [central_left_conj hz, show R.space.conj g δ = δ from hH hg]
  refine ⟨twistedUnitIntegral R.space F s U (R.space.left z δ) H hH' ν' ω hω Φ a height hv,
    U, hK, ho, L, gL, mL, fL, s, hH', mH, bH, mQ, bQ, dg, dh, dh', iH, iH', ν, ν', C, ω,
    hω, V, nV, iV, fV, Φ, a, height, hv, hν, hν', hopen, hcomp, hvol, ?_, rfl⟩
  intro f hf hcs
  let T := leftHomeomorph (R := R) ht z
  have he : twistedIntegrand R.space (R.space.left z δ) H hH' ω hω f
      (fun g => twistedWeight Φ a (height g)) hv =
      twistedIntegrand R.space δ H hH ω hω (f ∘ R.space.left z)
        (fun g => twistedWeight Φ a (height g)) hv := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      change f (R.space.conj g (R.space.left z δ)) * (ω g : ℂ) *
        twistedWeight Φ a (height g) = f (R.space.left z (R.space.conj g δ)) * (ω g : ℂ) *
          twistedWeight Φ a (height g)
      rw [central_left_conj hz]
  dsimp only
  rw [he, hc f hf hcs]
  exact hJ (f ∘ T) (hf.comp_continuous T.continuous) (hcs.comp_homeomorph T)

/-- Normalized orbital translation on the original row, in the given
test and Haar coordinates. -/
structure CentralAction (R : Ordinary A) [TopologicalSpace R.X] (z : R.G)
    (u : OrbitalTranslation A) (i : A.Index) : Prop where
  normalized : u.factor i = 1
  tests : LeftCovariant R z (A.eval i) (u.onDist (A.eval i))

theorem CentralAction.evaluation {u : OrbitalTranslation A} {i : A.Index}
    {z : R.G} (h : CentralAction R z u i) (ht : R.space.IsTopological)
    (hz : z ∈ Subgroup.center R.G) {δ : R.X} {H : Subgroup R.G} {x : ℂ}
    (he : IsUnitEvaluation.{a,b,e,t,l} F R (A.eval i) δ H x) :
    ∃ y, IsUnitEvaluation.{a,b,e,t,l} F R (A.eval (u.index i)) (R.space.left z δ) H y := by
  have hc := h.tests
  rw [OrbitalTranslation.onDist_eval, h.normalized, Units.val_one, one_smul] at hc
  exact he.central ht hz hc

namespace AuxiliaryArgument

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]
  {P : InducedRegular.{a,b,d,0,e,0} K} {j : P.L.rows.regular} {n : P.Y}
  {Γ : Type m} [Group Γ] [TopologicalSpace Γ] {γ : Γ}

/-- A central quotient on geometric points. Representatives of the
auxiliary invariant need only be equivariant up to conjugacy. -/
structure CentralLift (A : AuxiliaryArgument.{e,a,b,d,s} P j n) (γ : Γ) where
  H : Type h
  [grp : Group H]
  [top : TopologicalSpace H]
  [tg : IsTopologicalGroup H]
  [t2 : T2Space H]
  L : Type r
  [grp' : Group L]
  [top' : TopologicalSpace L]
  [tg' : IsTopologicalGroup L]
  [t2' : T2Space L]
  origin : CompactOrigin (P.aux n).ordinary H
  π : H →* L
  continuous : Continuous π
  kernel : ∀ c, π (origin.i (A.rows.height.center c)) = 1
  levi : Γ →* L
  closed : Topology.IsClosedEmbedding levi
  point : A.rows.Y → H
  translates : ∀ c y, IsConj (point (A.rows.action c y))
    (origin.i (A.rows.height.center c) * point y)
  base : IsConj (π (point (A.rows.d (A.p j.val)))) (levi γ)
  hausdorff : T2Space (P.aux n).ordinary.G
  localCompact : LocallyCompactSpace (P.aux n).ordinary.G
  countable : SecondCountableTopology (P.aux n).ordinary.G
  eval : ∀ i ∈ (A.rows.m.coeff A.index).support,
    ∃ δ S x, @IsUnitEvaluation.{a,b,e,0,0} K _ _ _ _ (P.aux n).aux (P.aux n).ordinary
      A.rows.height.topX ((P.aux n).aux.eval i) δ S x ∧ IsConj (origin.x δ) (point (A.rows.p i))
  action : ∀ c, ∀ i ∈ (A.rows.m.coeff A.index).support,
    @CentralAction _ (P.aux n).ordinary A.rows.height.topX
      (A.rows.height.center c) (A.rows.z c) i

attribute [instance] CentralLift.grp CentralLift.top CentralLift.tg CentralLift.t2
  CentralLift.grp' CentralLift.top' CentralLift.tg' CentralLift.t2'

variable {A : AuxiliaryArgument.{e,a,b,d,s} P j n}

omit [CharZero K] in
theorem CentralLift.invariant (Q : A.CentralLift γ) (c : (P.aux n).C) (y : A.rows.Y) :
    ConjClasses.mk (Q.π (Q.point (A.rows.action c y))) = ConjClasses.mk (Q.π (Q.point y)) := by
  have h := Q.π.map_isConj (Q.translates c y)
  rw [map_mul, Q.kernel, one_mul] at h
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr h

/-- Construct all translated evaluations and the projected class map from
the original evaluations and the central kernel relation. -/
def CentralLift.projection (Q : A.CentralLift γ) : A.Projection γ where
  H := Q.H
  L := Q.L
  origin := Q.origin
  π := Q.π
  continuous := Q.continuous
  levi := Q.levi
  closed := Q.closed
  invariant y := ConjClasses.mk (Q.π (Q.point y))
  central := Q.invariant
  base := ConjClasses.mk_eq_mk_iff_isConj.mpr Q.base
  T := { t2 := Q.hausdorff, lc := Q.localCompact, sc := Q.countable,
         topX := A.rows.height.topX, space := A.rows.height.action }
  eval := by
    intro c i hi
    let _ := A.rows.height.topX
    obtain ⟨δ, S, x, he, hx⟩ := Q.eval i hi
    obtain ⟨y, hy⟩ := (Q.action c i hi).evaluation A.rows.height.action
      (A.rows.height.central c) he
    refine ⟨_, S, y, hy, ?_⟩
    rw [Q.origin.compatible.left, map_mul, Q.kernel, one_mul, A.rows.classes, Q.invariant]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (Q.π.map_isConj hx)

end AuxiliaryArgument

end Langlands.Endoscopy.Weighted.Unramified
