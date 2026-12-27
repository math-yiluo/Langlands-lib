import Langlands.Endoscopy.Weighted.ReflectionWordBlocks

/-! # The reflection test on a placed row -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W : Type} {U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p}
  {H₀ H₁ : Type*} [Group H₀] [Group H₁] [MulDistribMulAction W H₀] [MulDistribMulAction W H₁]
  {ρ : H₀ →* H₁} {Z₀ : WeilTorus Y ρ}
  (b : R.CorootSystem hp reg Q q.s Z₀.representative)

variable (r : NormRoots X R)

open WeylCup
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y Z₀.representative) [Normal F K]
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction W a.orientation.signs}
namespace Placement
variable {q b r u} (Dg : q.Placement b R.powers r u (L := L) (c := c) (c' := c'))
  [CharZero Ω] (ε : rationalPoints S.toGrp)
  {J J' Y' : Type*} [Group J] [Group J'] [MulDistribMulAction Gal(Ω/F) J]
  [MulAction Gal(Ω/F) Y'] {B₀ : TwistedSpace J' Y'} {π : J →* J'} (t : PinnedTorus X B₀ π)
  {S₀ Y₀ A₀ : Type*} [Group S₀] [MulDistribMulAction Gal(Ω/F) S₀]
  [MulAction Gal(Ω/F) Y₀] [MulAction S₀ Y₀] [SMulDistribClass Gal(Ω/F) S₀ Y₀]
  {x₀ : MulAction.fixedPoints Gal(Ω/F) Y₀} [CommGroup A₀] [MulDistribMulAction Gal(Ω/F) A₀]
  (l : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 Gal(Ω/F) A₀ →* ℂˣ) {L₀ : ℂˣ}
  (i : OrbitEmbedding (l.orbit χ L₀) t)
  {J₁ J₂ Y₁ : Type*} [Group J₁] [Group J₂] [MulDistribMulAction Λ J₁]
  {B₁ : TwistedSpace J₂ Y₁} {π₁ : J₁ →* J₂} {T₁ : TwistedCoordinates Z B₁ π₁}
  (A₁ : Normalizers T₁) {J₃ J₄ : Type*} [Group J₃] [Group J₄] [MulDistribMulAction Λ J₃]
  (π₂ : J₃ →* J₄)


variable {Dg ε t l χ i A₁ π₂}
  (x : Dg.GeometricWords ε t l χ i A₁) (z : Dg.DualWords ε π₂)

open SignedAction.Words RootSigns Adjacent

variable {A₂ B₂ F₂ : Type*} {M₂ : Type} [CommGroup A₂] [CommGroup B₂] [CommGroup F₂] [CommGroup M₂]
  [MulDistribMulAction Λ M₂] {Z₂ : TorusComplex Λ A₂ B₂} {p₂ : Z₂.Map Z'}
  {b₂ : Λ →* MulAut F₂} {t₂ : a.orientation.signs.Coordinates b₂ Z₂} {w₂ : F₂ →* ℂˣ}
  {e₂ : Exponential t₂ c'.coordinates p₂ w₂} {E₂ : TorusLogCup Z p₂ M₂}
  {χ₂ : w₂.ker →* Ωˣ →* M₂}

/-- The common reference tori and their original period evaluations. -/
structure ReferenceCup (e₂ : Exponential t₂ c'.coordinates p₂ w₂)
    (E₂ : TorusLogCup Z p₂ M₂) (c : a.orientation.Evaluation δ Z) (χ₂ : w₂.ker →* Ωˣ →* M₂) where
  duality : e₂.Duality c.coordinates E₂ χ₂
  surj₀ : Function.Surjective p₂.f₀
  surj₁ : Function.Surjective p₂.f₁
  scalar : Function.Surjective w₂
  geom : ∀ y, Z.regular y
  dual : ∀ y, Z'.regular y
  geom₀ : ∀ y : M, ∃ t, t ^ 2 = y
  geom₁ : ∀ y : N, ∃ t, t ^ 2 = y
  dual₁ : ∀ y : N', ∃ t, t ^ 2 = y

/-- Positions of the two pairs of words at one simple reflection. -/
structure Direction (h : Λ) where
  index : a.Pos
  chamber : a.Pos → Bool
  first : ∃ ψ, (Dg.rowOrbit index).First (R.point ε) q.s ψ
  geom : x.word.ChamberWords chamber
  dual : z.word.ChamberWords chamber

variable {x z} {h : Λ} (d : Direction x z h)

/-- The ordinary comparison uses two rank-one parameters, one on each side. -/
structure PointData where
  geomIndex : Type
  dualIndex : Type
  geom : PointBlock d.geom h d.index geomIndex
  dual : PointBlock d.dual h d.index dualIndex

/-- Data for a multipliable reflection with positive geometric sign. -/
structure PeriodData (t₂ : a.orientation.signs.Coordinates b₂ Z₂) (E₂ : TorusLogCup Z p₂ M₂)
    (w₂ : F₂ →* ℂˣ) where
  O : Type
  geo₀ : Adjacent M (O → Ωˣ)
  geo₁ : Adjacent N (O → Ωˣ)
  log₀ : Adjacent A₂ (O → F₂)
  dual₀ : Adjacent M' (O → ℂˣ)
  diag : ℂˣ →* (O → ℂˣ)
  lift : F₂ →* (O → F₂)
  positive : PositiveBlock.{0,_,_,_,0,0,0,_,_} d.geom h d.index geo₀ geo₁ ((Dg.rows ε d.index).coefficient Ω)
  coroot : ∀ t, (c.coordinates.reorient d.chamber).coroot d.index t =
    geo₀.highest (fun _ => t ^ PinnedArgument.exponent (Dg.rows ε d.index).multiple)
  negative : NegativeBlock d.dual h d.index dual₀ diag
  action : log₀.CornerAction (t₂.reorient d.chamber) h d.index lift
  maps : log₀.Map dual₀ p₂.f₀ (Exponential.aux O w₂)
  comm : ∀ u, Exponential.aux O w₂ (lift u) = diag (w₂ u)
  α : w₂.ker → (O → Ωˣ) →* M₂
  eval : ∀ (u : p₂.f₀.ker) (y : w₂.ker), u.val = log₀.a (lift y.val) →
    ∀ v, E₂.right u v = α y (geo₁.α v)

/-- Data for a multipliable reflection with positive dual sign. -/
structure CubeData (t₂ : a.orientation.signs.Coordinates b₂ Z₂) (E₂ : TorusLogCup Z p₂ M₂)
    (w₂ : F₂ →* ℂˣ) where
  O : Type
  geo₀ : Adjacent M (O → Ωˣ)
  log₀ : Adjacent A₂ (O → F₂)
  log₁ : Adjacent B₂ (O → F₂)
  dual₀ : Adjacent M' (O → ℂˣ)
  dual₁ : Adjacent N' (O → ℂˣ)
  diag : Ωˣ →* (O → Ωˣ)
  scale : ℂˣ
  square : scale ^ 2 = FoldedLift.twoUnit ℂ
  negative : NegativeBlock d.geom h d.index geo₀ diag
  positive : PositiveBlock.{0,_,_,_,0,0,0,_,_} d.dual h d.index dual₀ dual₁ scale
  action : SliceAction log₀ log₁ (t₂.reorient d.chamber) h d.index
  maps₀ : log₀.Map dual₀ p₂.f₀ (Exponential.aux O w₂)
  maps₁ : log₁.Map dual₁ p₂.f₁ (Exponential.aux O w₂)
  ψ : (O → F₂) → (O → Ωˣ) →* M₂
  one : ψ 1 = 1
  first : ∀ v y, E₂.left v (geo₀.a y) = ψ (log₁.α v.val) y
  second : ∀ v y, E₂.left v (geo₀.b y) = ψ (log₁.β v.val) y

/-- Only require matrix data for the signs that occur on this row. -/
structure Blocks (t₂ : a.orientation.signs.Coordinates b₂ Z₂) (E₂ : TorusLogCup Z p₂ M₂)
    (w₂ : F₂ →* ℂˣ) : Prop where
  points : c.coordinates.root d.index x.v = 1 → c'.coordinates.root d.index z.v = 1 →
    Nonempty (PointData d)
  period : (Dg.rows ε d.index).multiple → c.coordinates.root d.index x.v = 1 →
    c'.coordinates.root d.index z.v = -1 → Nonempty (PeriodData d t₂ E₂ w₂)
  cube : (Dg.rows ε d.index).multiple → c.coordinates.root d.index x.v = -1 →
    c'.coordinates.root d.index z.v = 1 → Nonempty (CubeData d t₂ E₂ w₂)

variable [Fintype D.I] (hb : T.θ.indexEquiv '' D.simple = D.simple) (ha : a.Lifts)
  (hv : r.HasValues ε t.ν) (hd : ∀ h, ∃ σ : Ω →+* Ω, ∀ t, (δ h t : Ω) = σ t)
  (B₀ : ReferenceCup e₂ E₂ c χ₂)

/-- Comparison for one row, before taking the trace of the cup. -/
theorem Direction.test [IsAlgClosed Ω] (H₀ : Blocks d t₂ E₂ w₂) :
    ReflectionTest B₀.duality.cup h (x.input z hb ha hv hd).fill (z.input x hb ha hv hd).fill := by
  have hG : ∀ b j u, δ b ((Dg.rows ε (a.orientation.signs.back b j)).argument u) =
      (Dg.rows ε j).argument (δ b u) := by
    intro b j u
    rw [x.invariant z hb ha hv hd]
    obtain ⟨σ,hσ⟩ := hd b
    exact (Dg.rows ε j).map_argument _ σ hσ u
  have hD : ∀ b j u, WeilInversion.argument (Dg.rows ε (a.orientation.signs.back b j)).multiple u =
      WeilInversion.argument (Dg.rows ε j).multiple u := by
    intro b j u
    rw [x.invariant z hb ha hv hd]
  have H := x.chamberPair z hb ha hv hd d.chamber B₀.geom B₀.dual
  rcases (x.reflectionCase z hv d.index).mpr d.first with ⟨hx,hz⟩ | ⟨hm,hx,hz⟩ | ⟨hm,hx,hz⟩
  · obtain ⟨P⟩ := H₀.points hx hz
    exact ShiftedPointNorm.test _
      (P.geom.point (fun j => (Dg.rows ε j).argument) hG
        (fun j => (Dg.rows ε j).argument_ratio _) B₀.geom B₀.geom₁)
      (P.dual.point (fun j => WeilInversion.argument (Dg.rows ε j).multiple) hD
        (fun j => (Dg.rows ε j).dual_ratio _) B₀.dual B₀.dual₁)
  · obtain ⟨P⟩ := H₀.period hm hx hz
    refine H.period B₀.duality P.positive.slice B₀.geom₀ B₀.geom₁ (unit_power zero_lt_two)
      P.action P.maps (Exponential.aux_surjective _ B₀.scalar) B₀.scalar P.comm P.α P.eval ?_
      (k := -1) (by simp) (P.negative.corner _ hz)
    exact P.positive.support (fun j => (Dg.rows ε j).argument) hG
      (fun j => (Dg.rows ε j).argument_ratio _) B₀.geom _ (P.coroot _)
      ((Dg.rows ε d.index).coefficient_sq hm)
  · obtain ⟨P⟩ := H₀.cube hm hx hz
    refine H.cube B₀.duality P.positive.slice P.action (fun _ => ⟨B₀.dual _,trivial⟩)
      _ P.maps₀ P.maps₁ B₀.surj₀ B₀.surj₁ B₀.scalar P.ψ P.one P.first P.second
      (P.negative.corner _ hx) ?_
    refine P.positive.support (fun j => WeilInversion.argument (Dg.rows ε j).multiple) hD
      (fun j => (Dg.rows ε j).dual_ratio _) B₀.dual _ ?_
      ((Dg.rows ε d.index).dual_coefficient _ P.square)
    rw [WeilInversion.argument_one _ _ (Or.inl rfl),map_one]
    exact (map_one P.dual₀.highest).symm

open groupCohomology

variable [IsAlgClosed Ω] [MulDistribMulAction W M₂]
  (ι₂ : H2 (Rep.ofMulDistribMulAction W M₂) →+ Additive ℂˣ)
  (base : ∀ g (n : M₂), L.j g • n = g • n) (fixed : ∀ k (n : M₂), L.ρ k • n = n)
  (blocks : ∀ k, ∃ d : Direction x z (L.ρ (L.cs.simple k)), Blocks d t₂ E₂ w₂)

/-- The signed model obtained from placed rows without taking a
reflection-test hypothesis. -/
def ReferenceCup.signed : SignedModel L c.coordinates c'.coordinates :=
  x.model z hb ha hv hd (e₂.surj₀ B₀.surj₀ B₀.scalar) (e₂.surj₁ B₀.surj₁ B₀.scalar)
    B₀.duality.cup ι₂ base fixed (by
      intro k
      obtain ⟨d,h⟩ := blocks k
      exact d.test hb ha hv hd B₀ h)

variable [CharZero K] [IsTopologicalGroup W] [IsTopologicalGroup U']
  (d₀ : q.WeilLift p (q.gauges b))
  (hw : WeilExpansion (b := b) (u := u) z.words d₀)
  (had : q.AdaptedData ε) (hg : t.r = b.special q.a)
  (hl : ∀ σ, i.incl (l.r σ).val = t.sc (b.product (q.lieData b ε) σ))

include hw had hg hl in
/-- Apply the pinning reduction with this particular signed model. -/
theorem ReferenceCup.relative
    {B₃ : Dg.Logarithms (B₀.signed hb ha hv hd ι₂ base fixed blocks)}
    {hY : ∀ f, Y.regular f ↔ Continuous f}
    (E₀ : Dg.Pairings (B₀.signed hb ha hv hd ι₂ base fixed blocks) d₀ B₃ hY)
    (hc : Continuous p) (hs : q.AllSigns ε) (ht : IsLocallyConstant t.v)
    (hasym : ∀ j, ¬R.Symmetric j → ∀ y, y ≠ 0 → q.χ j y = 1) :
    q.relativeConstant Q t Z₀ l ε i.j =
      (((B₀.signed hb ha hv hd ι₂ base fixed blocks).model.reference)⁻¹ : ℂˣ) := by
  have P₀ : Dg.PinnedData (B₀.signed hb ha hv hd ι₂ base fixed blocks) ε d₀ t l χ i A₁ π₂ :=
    x.pinned z hb ha hv hd _ _ _ _ _ _ _ d₀ hw had hg hl
  exact P₀.relative E₀ hc hs ht hasym

end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
