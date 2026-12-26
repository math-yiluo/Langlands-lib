import Langlands.Endoscopy.Weighted.DiagramPlacementRows
import Langlands.Endoscopy.Weighted.DiagramPinnedReduction

/-! # Transport before correcting the two normalizer ratios -/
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

/-- Uncorrected geometric ratio in reference coordinates with transport
of both pinnings and the point of the twisted space. -/
structure GeometricWords where
  y : Y₁
  v : N
  places : T₁.places y A₁.g v
  word : L.Words c.coordinates T₁.j A₁.ambient A₁.lie A₁.g v
    (fun j => (Dg.rows ε j).outerSign Ω)
    (fun j => (Dg.rows ε j).innerSign (c.coordinates.root j v))
  shift : M
  φ : J →* J₁
  equiv : ∀ w g, φ (p w • g) = Dg.i w • φ g
  torus : ∀ v, φ (t.based v) = T₁.j (Dg.g.f₀ v)
  ambient : ∀ w, φ (t.basedWord (p w)) = A₁.ambient (Dg.i w)
  lie : ∀ w, φ (l.basedWord t χ i (p w)) = A₁.lie (Dg.i w)
  discrepancy : φ (l.discrepancy t χ i) = T₁.j shift * A₁.g
  point : T₁.places y (φ (l.discrepancy t χ i)) (Dg.g.f₁ t.ν)
  regular : Z.regular (word.corrected (fun j => (Dg.rows ε j).argument))

/-- Transport from the common dual pair of words to the two lifts of
the Weil parameter. No correction by a root argument is in the ratio. -/
structure DualWords where
  words : Z₀.Words
  j : M' →* J₃
  ad : N' →* J₄
  θ : MulAut J₄
  n : Λ → J₃
  m : Λ → J₃
  g : J₃
  s₀ : J₄
  v : N'
  point : ad v = π₂ g * s₀ * (θ (π₂ g))⁻¹
  word : L.Words c'.coordinates j n m g v
    (fun i => (Dg.rows ε i).outerSign ℂ)
    (fun i => (Dg.rows ε i).innerSign (c'.coordinates.root i v))
  shift : U'
  φ : J₃ →* H₀
  ψ : J₄ →* H₁
  equiv : ∀ w g, φ (Dg.i w • g) = w • φ g
  projection : ∀ g, ψ (π₂ g) = ρ (φ g)
  twist : ∀ y, ψ (θ y) = Z₀.θ (ψ y)
  torus : ∀ v, φ (j v) = Z₀.sc (Dg.f.f₀ v)
  adjoint : ∀ v, ψ (ad v) = Z₀.ad (Dg.f.f₁ v)
  comm : ∀ v y, Z₀.ad (Dg.f.f₁ v) * ρ (Z₀.sc y) = ρ (Z₀.sc y) * Z₀.ad (Dg.f.f₁ v)
  ambient : ∀ w, φ (n (Dg.i w)) = words.n w
  endoscopic : ∀ w, φ (m (Dg.i w)) = words.m w
  conjugator : words.g = Z₀.sc shift * φ g
  origin : ψ s₀ = words.s₀
  regular : Z'.regular (word.corrected (fun i => WeilInversion.argument (Dg.rows ε i).multiple))

variable {Dg ε t l χ i A₁ π₂}
  (x : Dg.GeometricWords ε t l χ i A₁) (z : Dg.DualWords ε π₂)

theorem GeometricWords.change : Dg.g.f₁ t.ν = x.v * Z.d x.shift :=
  T₁.change x.shift x.places (x.discrepancy ▸ x.point)

omit [CharZero Ω] in
theorem DualWords.change : Z₀.s = Dg.f.f₁ z.v * Y.d z.shift := by
  refine z.words.point_change (z.φ z.g) z.shift _ z.conjugator ?_ (z.comm z.v z.shift)
  rw [← z.adjoint,z.point,map_mul,map_mul,map_inv,z.projection,z.twist,z.projection,z.origin]

variable [Fintype D.I] (hb : T.θ.indexEquiv '' D.simple = D.simple) (ha : a.Lifts)
  (hv : r.HasValues ε t.ν) (hd : ∀ h, ∃ σ : Ω →+* Ω, ∀ t, (δ h t : Ω) = σ t)

include x z hb ha hv hd in
theorem GeometricWords.invariant (g : Λ) (k : a.Pos) :
    Dg.rows ε (a.orientation.signs.back g k) = Dg.rows ε k := by
  apply a.rows_back ha c c' _ x.v z.v
  · intro j
    have he := Dg.reads ε hb ha t.ν hv Z₀.cycle z.v z.shift z.change j
    rw [x.change,map_mul,c.coordinates.kills,mul_one] at he
    exact he
  · exact fun h => ⟨_,x.word.point h⟩
  · exact fun h => ⟨_,z.word.point h⟩
  · intro h
    obtain ⟨σ,hσ⟩ := hd h
    apply Units.ext
    rw [hσ,Units.val_neg,Units.val_one,map_neg,map_one]

def GeometricWords.input : L.Input c.coordinates :=
  geometricCycle (Dg.rows ε) (x.invariant z hb ha hv hd) x.word hd x.regular

def DualWords.input : L.Input c'.coordinates :=
  dualCycle (Dg.rows ε) (x.invariant z hb ha hv hd) z.word z.regular

def GeometricWords.corrected : GeometricInput A₁ (x.input z hb ha hv hd) :=
  geometricWords (Dg.rows ε) (x.invariant z hb ha hv hd) x.word hd x.regular x.y x.places

def DualWords.corrected : DualInput π₂ (z.input x hb ha hv hd) :=
  dualWords (π := π₂) (Dg.rows ε) (x.invariant z hb ha hv hd) z.word z.regular z.ad z.θ z.s₀ z.point

def GeometricWords.forward : Dg.PinningTransport ε t l χ i A₁ (x.input z hb ha hv hd)
    (x.corrected z hb ha hv hd) where
  v := x.shift
  φ := x.φ
  equiv := x.equiv
  torus := x.torus
  ambient := x.ambient
  lie := x.lie
  discrepancy := x.discrepancy
  point := x.point
  rows := rfl

def DualWords.backward : Dg.WeilTransport ε (z.corrected x hb ha hv hd) z.words where
  t := z.shift
  φ := z.φ
  ψ := z.ψ
  equiv := z.equiv
  projection := z.projection
  twist := z.twist
  torus := z.torus
  adjoint := z.adjoint
  comm := z.comm
  ambient := z.ambient
  endoscopic := z.endoscopic
  conjugator := z.conjugator
  origin := z.origin
  rows := rfl

open groupCohomology

variable {N₀ : Type} [CommGroup N₀] [MulDistribMulAction Λ N₀] [MulDistribMulAction W N₀]
  {U₂ V₂ : Type*} [CommGroup U₂] [CommGroup V₂] {Z₂ : TorusComplex Λ U₂ V₂}
  {exp : Z₂.Map c'.coordinates.common.full}
  (h₀ : Function.Surjective exp.f₀) (h₁ : Function.Surjective exp.f₁)
  (cup : TorusLogCup c.coordinates.common.full exp N₀)
  (traceMap : H2 (Rep.ofMulDistribMulAction W N₀) →+ Additive ℂˣ)
  (base : ∀ g (n : N₀), L.j g • n = g • n) (trivial : ∀ k (n : N₀), L.ρ k • n = n)
  (test : ∀ b, ReflectionTest cup (L.ρ (L.cs.simple b))
    (x.input z hb ha hv hd).fill (z.input x hb ha hv hd).fill)

/-- Model with the two cycles computed from the original word ratios. -/
def GeometricWords.model : SignedModel L c.coordinates c'.coordinates where
  N := N₀
  A := U₂
  B := V₂
  L := Z₂
  p := exp
  h₀ := h₀
  h₁ := h₁
  E := cup
  «ι» := traceMap
  base := base
  trivial := trivial
  geom := x.input z hb ha hv hd
  dual := z.input x hb ha hv hd
  test := test

variable [CharZero K] [IsTopologicalGroup W] [IsTopologicalGroup U']
  (d : q.WeilLift p (q.gauges b))

/-- Assemble the pinning comparison for these particular cycles using the
root expansions of the original geometric and Weil terms. -/
def GeometricWords.pinned (hw : WeilExpansion (b := b) (u := u) z.words d)
    (had : q.AdaptedData ε) (hg : t.r = b.special q.a)
    (hl : ∀ σ, i.incl (l.r σ).val = t.sc (b.product (q.lieData b ε) σ)) :
    Dg.PinnedData (x.model z hb ha hv hd h₀ h₁ cup traceMap base trivial test) ε d t l χ i A₁ π₂ where
  geometric := x.corrected z hb ha hv hd
  dual := z.corrected x hb ha hv hd
  words := z.words
  forward := x.forward z hb ha hv hd
  backward := z.backward x hb ha hv hd
  expansion := hw
  adapted := had
  values := hv
  groupProduct := hg
  lieProduct := hl

end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
