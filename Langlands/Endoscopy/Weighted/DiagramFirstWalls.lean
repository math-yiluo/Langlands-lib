import Langlands.Endoscopy.Weighted.DiagramWallTests
import Langlands.Endoscopy.Weighted.SignedReferenceValue

/-! # The reflection walls of the first group -/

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

variable {A₂ B₂ : Type*} {F₂ : Type} {M₂ : Type} [CommGroup A₂] [CommGroup B₂] [CommGroup F₂] [CommGroup M₂]
  [MulDistribMulAction Λ M₂] {Z₂ : TorusComplex Λ A₂ B₂} {p₂ : Z₂.Map Z'}
  {b₂ : Λ →* MulAut F₂} {t₂ : a.orientation.signs.Coordinates b₂ Z₂} {w₂ : F₂ →* ℂˣ}
  {e₂ : Exponential t₂ c'.coordinates p₂ w₂} {E₂ : TorusLogCup Z p₂ M₂}
  {χ₂ : w₂.ker →* Ωˣ →* M₂}

open DiagramAmbient WeylCup.AbsoluteTorus.ScalarMap
namespace Direction

namespace PairTori
open Sections
variable {x z} [Fintype D.I] [Fintype G.I] {I' : Type} [Fintype I']
  (A₃ : PairTori (D := D) (Ω := Ω) E₂ w₂)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  (sG : x.word.Sections D.I G.I) (sD : z.word.Sections D.I I')

open Multiplicative

/-- Absolute coordinates of the original points up to boundaries, and the
lifts of the action on the first group. -/
structure FirstWalls (A₃ : PairTori (D := D) (Ω := Ω) E₂ w₂)
    (hb : T.θ.indexEquiv '' D.simple = D.simple) (t₂ : a.orientation.signs.Coordinates b₂ Z₂)
    (x : Dg.GeometricWords ε t l χ i A₁) (z : Dg.DualWords ε π₂) where
  origin : D'.X →+ Additive Ωˣ
  central : HasDiagramCentralizerRoots C origin
  first : HasDiagramFirstRoots C origin q.s
  folding : DiagramFolding C
  geometric : ∃ v, ∀ (y : D.datum.rootSpan ℤ) (ξ : D'.X),
    (∀ u, D.datum.toLinearMap y.val u = D'.datum.toLinearMap ξ (T.π u)) →
      A₃.geo.ad (x.v * Z.d v) (ofAdd y) = (origin ξ).toMul
  endoscopic : ∃ v, ∀ y : D.datum.flip.rootSpan ℤ,
    A₃.duals.ad (z.v * Z'.d v) (ofAdd y) = (q.s y.val).toMul
  twistG : A₃.geo.τ = T.θ.indexEquiv ∨ A₃.geo.τ = T.θ.indexEquiv.symm
  twistD : A₃.duals.τ = T.θ.indexEquiv ∨ A₃.duals.τ = T.θ.indexEquiv.symm
  twistL : A₃.logs.τ = T.θ.indexEquiv ∨ A₃.logs.τ = T.θ.indexEquiv.symm
  n : a.Pos → ℤ
  m : a.Pos → ℤ
  odd : ∀ j, Odd (n j)
  sign : ∀ j, m j = 1 ∨ m j = -1
  powersG : ∀ j, A₃.geo.PowerCoordinates c.coordinates j (C.corootNorm j.val) (C.rootNorm j.val)
    (PinnedArgument.exponent (Dg.rows ε j).multiple) 1
  powersL : ∀ j, A₃.logs.PowerCoordinates t₂ j (C.rootNorm j.val) (C.corootNorm j.val) (n j) (m j)
  pull : Λ → Equiv.Perm D.I
  restrict : ∀ h j, diagramRestriction C (pull h j) = (diagramRestriction C j).comp (a.act h)
  character : ∀ h j v, A₃.logs.root j (Z₂.act₁ h v) = b₂ h (A₃.logs.root (pull h j) v)
  simple : L.J → A.I
  positive : ∀ k, a.positive (C.firstDirection hb central (simple k)).val
  reflect : ∀ k y, a.act (L.ρ (L.cs.simple k)) y = G.datum.coreflection (C.barredIndex (simple k)) y
  lift : L.J → D.datum.weylGroup
  index : ∀ k, (lift k).val.indexEquiv = pull (L.ρ (L.cs.simple k))
  actionG : ∀ k, A₃.geo.Acts (L.ρ (L.cs.simple k)) (lift k).val.weightEquiv (lift k).val.coweightEquiv
  actionL : ∀ k, A₃.logs.Acts (L.ρ (L.cs.simple k)) (lift k).val.coweightEquiv (lift k).val.weightEquiv
  scalarG : ∀ k t, δ (L.ρ (L.cs.simple k)) t = t
  scalarL : ∀ k t, b₂ (L.ρ (L.cs.simple k)) t = t

namespace FirstWalls
variable {A₃ hb sG sD} (H₃ : A₃.FirstWalls hb t₂ x z)
  (hv : r.HasValues ε t.ν) (B₃ : ReferenceCup e₂ E₂ c χ₂)

omit [Fintype G.I] in
include H₃ in
theorem lifts : a.Lifts := fun h => ⟨H₃.pull h,fun j y => DFunLike.congr_fun (H₃.restrict h j) y⟩

omit [Fintype G.I] in
theorem geom_value (j : a.Pos) : c.root j.val x.v = C.normValue hb H₃.origin j.val := by
  obtain ⟨v,he⟩ := H₃.geometric
  change c.coordinates.root j x.v = _
  have hu := (H₃.powersG j).root (x.v * Z.d v)
  rw [map_mul,c.coordinates.kills,mul_one,zpow_one,he _ _ (C.norm_pair hb j.val).2] at hu
  exact hu

omit [Fintype G.I] in
include H₃ B₃ in
theorem dual_value (j : a.Pos) : c'.root j.val z.v = C.dualValue hb q.s j.val ∨
    c'.root j.val z.v = (C.dualValue hb q.s j.val)⁻¹ := by
  obtain ⟨v,he⟩ := H₃.endoscopic
  have hu := (A₃.ex.powers e₂ B₃.scalar B₃.surj₁ (H₃.powersL j)).root (z.v * Z'.d v)
  rw [map_mul,c'.coordinates.kills,mul_one,he,(C.norm_pair hb j.val).1] at hu
  rcases H₃.sign j with h|h
  · rw [h,zpow_one] at hu
    exact Or.inl hu
  · rw [h,zpow_neg_one] at hu
    exact Or.inr hu

def pos (k : L.J) : a.Pos := ⟨C.firstDirection hb H₃.central (H₃.simple k),H₃.positive k⟩

def chamber (k : L.J) : a.AdjacentChamber (L.ρ (L.cs.simple k)) (H₃.pos k) :=
  (a.first_chamber hb H₃.central _ _ (H₃.simple k) rfl (H₃.reflect k)).some

omit [Fintype G.I] in
theorem lift_eq (k : L.J) : H₃.lift k = C.wallReflection hb (H₃.pos k).val := by
  refine C.wall_unique hb H₃.central H₃.folding (H₃.chamber k)
    (j := C.barredIndex (H₃.simple k)) rfl _ ?_
  intro j
  rw [H₃.index,H₃.restrict,LinearMap.comp_apply,H₃.reflect]

/-- Representatives are needed only for the chambers attached to the
simple roots and are taken in a single pair of sections on each side. -/
structure Representatives (H₃ : A₃.FirstWalls hb t₂ x z) (sG : x.word.Sections D.I G.I)
    (sD : z.word.Sections D.I I') : Prop where
  geometric : ∀ k, WallRepresentatives sG (H₃.chamber k) A₃.g
  dual : ∀ k, WallRepresentatives sD (H₃.chamber k) A₃.u

variable {H₃} (R₃ : H₃.Representatives sG sD)

/-- Recover the placed first-root condition and the absolute wall action. -/
def Representatives.wall (k : L.J) : A₃.Wall hb t₂ sG sD (L.ρ (L.cs.simple k)) where
  index := H₃.pos k
  w := H₃.chamber k
  first := (x.first_iff z hb H₃.lifts hv H₃.central H₃.first _ (H₃.geom_value _) (H₃.dual_value B₃ _)).mpr
    ⟨H₃.simple k,rfl⟩
  geo := R₃.geometric k
  dual := R₃.dual k
  twistG := H₃.twistG
  twistD := H₃.twistD
  twistL := H₃.twistL
  actionG := by rw [← H₃.lift_eq k]; exact H₃.actionG k
  actionL := by rw [← H₃.lift_eq k]; exact H₃.actionL k
  pull h j := ⟨_,H₃.restrict h j,H₃.character h j⟩
  scalarG := H₃.scalarG k
  scalarL := H₃.scalarL k
  mG := 1
  n := H₃.n (H₃.pos k)
  mL := H₃.m (H₃.pos k)
  odd := H₃.odd (H₃.pos k)
  powersG := H₃.powersG (H₃.pos k)
  powersL := H₃.powersL (H₃.pos k)

variable (hd : ∀ h, ∃ σ : Ω →+* Ω, ∀ t, (δ h t : Ω) = σ t)
include R₃ hv B₃ hd in
theorem Representatives.blocks (k : L.J) :
    ∃ d : Direction x z (L.ρ (L.cs.simple k)), Blocks d t₂ E₂ w₂ :=
  ⟨_,(R₃.wall hv B₃ k).blocks H₃.lifts hd B₃⟩

open groupCohomology
variable [IsAlgClosed Ω] [MulDistribMulAction W M₂]
  (ι₂ : H2 (Rep.ofMulDistribMulAction W M₂) →+ Additive ℂˣ)
  (base : ∀ g (n : M₂), L.j g • n = g • n) (fixed : ∀ k (n : M₂), L.ρ k • n = n)

/-- The common signed model computed from the representatives. -/
def Representatives.signed : SignedModel L c.coordinates c'.coordinates :=
  B₃.signed hb H₃.lifts hv hd ι₂ base fixed (R₃.blocks hv B₃ hd)

variable [CharZero K] [IsTopologicalGroup W] [IsTopologicalGroup U']
  (d₀ : q.WeilLift p (q.gauges b))
  (hw : WeilExpansion (b := b) (u := u) z.words d₀)
  (had : q.AdaptedData ε) (hg : t.r = b.special q.a)
  (hl : ∀ σ, i.incl (l.r σ).val = t.sc (b.product (q.lieData b ε) σ))

include hw had hg hl in
/-- The relative constant is computed by the two original pairs of words
restricted to the reference action. -/
theorem Representatives.relative_raw
    {B₄ : Dg.Logarithms (R₃.signed hv B₃ hd ι₂ base fixed)}
    {hY : ∀ f, Y.regular f ↔ Continuous f}
    (E₀ : Dg.Pairings (R₃.signed hv B₃ hd ι₂ base fixed) d₀ B₄ hY)
    (hc : Continuous p) (hs : q.AllSigns ε) (ht : IsLocallyConstant t.v)
    (hasym : ∀ j, ¬R.Symmetric j → ∀ y, y ≠ 0 → q.χ j y = 1) :
    q.relativeConstant Q t Z₀ l ε i.j =
      ((WeylCup.value E₂ B₃.surj₀ B₃.surj₁ ι₂ L.j base (x.word.y,x.v) (z.word.y,z.v))⁻¹ : ℂˣ) :=
  B₃.relative_raw hb H₃.lifts hv hd ι₂ base fixed (R₃.blocks hv B₃ hd)
    d₀ hw had hg hl E₀ hc hs ht hasym

end FirstWalls
end PairTori
end Direction
end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
