import Langlands.Endoscopy.Weighted.DiagramSectionChamber

/-! # Reflection directions from absolute sections at a first root -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.SignedAction.Words
open Nonstandard Principal DiagramRootSymmetry
open scoped Classical
universe u₁ u₂ u₃ v₁ v₂ v₃

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {Λ Γ : Type} [Group Λ] [Group Γ] {a : DiagramRootSymmetry C Λ}
  {J M N : Type*} [Group J] [MulDistribMulAction Λ J] [CommGroup M] [CommGroup N]
  {n m : Λ → J} {j : M →* J} {K : Type} [Field K] {δ : Λ →* MulAut Kˣ}
  {X : TorusComplex Λ M N} {r : a.orientation.signs.Coordinates δ X}
  {L : SignedAction Γ a.orientation.signs} {g : J} {v : N} {A₀ B₀ : a.Pos → Kˣ}

/-- The two absolute sections giving a pair of words, with labels in the
same torus after conjugating the inner embedding. -/
structure Sections (x : L.Words r j n m g v A₀ B₀) (I I' : Type) [Fintype I] [Fintype I'] where
  outer : AbsoluteWord.{_,u₁,u₂,u₃} I n
  inner : AbsoluteWord.{_,v₁,v₂,v₃} I' m
  p : outer.Projected a j (fun i => r.coroot i (A₀ i))
  q : inner.Projected a ((MulAut.conj g⁻¹).toMonoidHom.comp j) (fun i => r.coroot i (B₀ i))

namespace Sections
variable {x : L.Words r j n m g v A₀ B₀} {I I' : Type} [Fintype I] [Fintype I']
  (s : x.Sections I I') {h : Λ} {i : a.Pos} (w : a.AdjacentChamber h i)
  (hs : ∀ t, δ h t = t) {O : Type}

def words : x.ChamberWords w.signs := x.atChamber s.p s.q w

def point (b : ReflectionBlock X h (O → Kˣ)) (hd : b.Diagonal r i)
    (hp : b.WordParameter j v ((s.words w).first h) (g * (s.words w).second h * (h • g)⁻¹)) :
    PointBlock (s.words w) h i O where
  block := b
  single := w.single
  back := w.back
  scalar := hs
  diagonal := by simpa only [ReflectionBlock.Diagonal, RootSigns.Coordinates.reorient,
    w.unchanged, Bool.false_eq_true, ite_false] using hd
  parameter := hp

open Matrix
open scoped MatrixGroups

def negative (R : Adjacent M (O → Kˣ)) (d : Kˣ →* (O → Kˣ))
    (hd : ∀ u, r.coroot i u = R.highest (d u)) (hm : d (-1) = fun _ => -1)
    (φ : (O → SL(3,K)) →* J) (hf : R.Matrices j φ) (c : O → Kˣ)
    (hn : (s.words w).first h = φ (fun _ => FoldedLift.longest K))
    (hl : g * (s.words w).second h * (h • g)⁻¹ = φ (fun l => FoldedLift.corner
      (FoldedLift.rescale ![c l,1] (FoldedLift.reflection K)))) :
    NegativeBlock (s.words w) h i R d where
  single := w.single
  back := w.back
  scalar := hs
  diagonal := by simpa only [RootSigns.Coordinates.reorient,w.unchanged,
    Bool.false_eq_true,ite_false] using hd
  sign := hm
  φ := φ
  matrix := hf
  c := c
  ambient := hn
  inner := hl

end Sections
end Langlands.Endoscopy.Weighted.WeylCup.SignedAction.Words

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

variable [Fintype D.I] (hb : T.θ.indexEquiv '' D.simple = D.simple) (ha : a.Lifts)
  (hv : r.HasValues ε t.ν) {ε₀ : D'.X →+ Additive Ωˣ} (hc : HasDiagramCentralizerRoots C ε₀)
  (hf : HasDiagramFirstRoots C ε₀ q.s) (j : a.Pos)
  (hx : c.root j.val x.v = C.normValue hb ε₀ j.val)
  (hz : c'.root j.val z.v = C.dualValue hb q.s j.val ∨
    c'.root j.val z.v = (C.dualValue hb q.s j.val)⁻¹)

variable {x z j} {h : Λ} [Fintype G.I] {I' : Type} [Fintype I']
  (outer : x.word.Sections D.I G.I) (dual : z.word.Sections D.I I')

/-- Reorient all four sections using the wall for the barred root. -/
def Direction.fromSections (i₀ : A.I) (hi : C.firstDirection hb hc i₀ = j.val)
    (hw : ∀ y, a.act h y = G.datum.coreflection (C.barredIndex i₀) y) : Direction x z h :=
  let w := (a.first_chamber hb hc h j i₀ hi hw).some
  Direction.ofFirst hb ha hv hc hf hx hz i₀ hi w.signs (outer.words w) (dual.words w)

end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
