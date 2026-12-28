import Langlands.Endoscopy.Weighted.DiagramPairData
import Langlands.Endoscopy.Weighted.DiagramWallRepresentatives
import Langlands.Endoscopy.Weighted.DiagramScalarAction

/-! # Reflection tests from the absolute representatives of a wall -/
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

/-- A wall and its two families of absolute representatives, using
lattice actions on the geometric and logarithmic sides. -/
structure Wall (A₃ : PairTori (D := D) (Ω := Ω) E₂ w₂)
    (hb : T.θ.indexEquiv '' D.simple = D.simple) (t₂ : a.orientation.signs.Coordinates b₂ Z₂)
    (sG : x.word.Sections D.I G.I) (sD : z.word.Sections D.I I') (h : Λ) where
  index : a.Pos
  w : a.AdjacentChamber h index
  first : ∃ ψ, (Dg.rowOrbit index).First (R.point ε) q.s ψ
  geo : WallRepresentatives sG w A₃.g
  dual : WallRepresentatives sD w A₃.u
  twistG : A₃.geo.τ = T.θ.indexEquiv ∨ A₃.geo.τ = T.θ.indexEquiv.symm
  twistD : A₃.duals.τ = T.θ.indexEquiv ∨ A₃.duals.τ = T.θ.indexEquiv.symm
  twistL : A₃.logs.τ = T.θ.indexEquiv ∨ A₃.logs.τ = T.θ.indexEquiv.symm
  actionG : A₃.geo.Acts h (C.wallReflection hb index.val).val.weightEquiv
    (C.wallReflection hb index.val).val.coweightEquiv
  actionL : A₃.logs.Acts h (C.wallReflection hb index.val).val.coweightEquiv
    (C.wallReflection hb index.val).val.weightEquiv
  pull : WallPairs.InDatum.Pulls a A₃.logs b₂
  scalarG : ∀ t, δ h t = t
  scalarL : ∀ t, b₂ h t = t
  mG : ℤ
  n : ℤ
  mL : ℤ
  odd : Odd n
  powersG : A₃.geo.PowerCoordinates c.coordinates index (C.corootNorm index.val) (C.rootNorm index.val)
    (PinnedArgument.exponent (Dg.rows ε index).multiple) mG
  powersL : A₃.logs.PowerCoordinates t₂ index (C.rootNorm index.val) (C.corootNorm index.val) n mL

namespace Wall
variable {A₃ hb sG sD} {h : Λ} (H₃ : A₃.Wall hb t₂ sG sD h)
  (ha : a.Lifts) (hd : ∀ h, ∃ σ : Ω →+* Ω, ∀ t, (δ h t : Ω) = σ t)
  (B₃ : ReferenceCup e₂ E₂ c χ₂)

def direction : Direction x z h where
  index := H₃.index
  chamber := H₃.w.signs
  first := H₃.first
  geom := sG.words H₃.w
  dual := sD.words H₃.w

include B₃ ha hd in
/-- All the data for the sign cases come from the same four sections. -/
theorem blocks : Blocks H₃.direction t₂ E₂ w₂ := by
  have hD := A₃.ex.acts B₃.scalar B₃.surj₁ H₃.actionL
  have pD := A₃.ex.powers e₂ B₃.scalar B₃.surj₁ H₃.powersL
  have sD₀ : ∀ t, (1 : Λ →* MulAut ℂˣ) h t = t := fun _ => rfl
  constructor
  · intro hx hz
    have eg := A₃.geo.geometric_realizes H₃.w hb (C.twist_restrict _ H₃.twistG) H₃.actionG
    have eu := A₃.duals.dual_realizes H₃.w hb (C.twist_restrict _ H₃.twistD) hD
    exact ⟨⟨C.highestLifts H₃.index.val,C.highestLifts H₃.index.val,
      A₃.geo.geometricPoint H₃.w hb sG H₃.scalarG _ H₃.actionG (fun t => ⟨_,H₃.powersG.coroot t⟩)
        (H₃.geo.parameter hb H₃.twistG eg (fun p => p.geometric hb) hx),
      A₃.duals.dualPoint H₃.w hb sD sD₀ _ hD (fun t => ⟨_,pD.coroot t⟩)
        (H₃.dual.parameter hb H₃.twistD eu (fun p => p.dual hb) hz)⟩⟩
  · intro hm hx hz
    let b₃ := WallPairs.ofMultiple hb ((Dg.rows_multiple ε hb ha H₃.index).mp hm)
    obtain ⟨F₀⟩ := H₃.geo.folded b₃ hx
    obtain ⟨F₁⟩ := H₃.dual.corner b₃ hz
    refine ⟨A₃.period H₃.direction hb b₃ H₃.w rfl H₃.actionL H₃.scalarL H₃.n H₃.powersG.coroot
      H₃.powersL.coroot ?_ ?_⟩
    · refine (F₀.lift (b₃.geometric hb)).positive hb H₃.twistG H₃.scalarG H₃.actionG
        (C.wall_weight hb _) (C.wall_coweight hb _) (b₃.reflect_coroot hb)
        ((MonoidHom.id Ωˣ) ^ H₃.mG) H₃.powersG.root ?_
      intro b
      obtain ⟨σ,hσ⟩ := hd b
      exact Units.ext ((hσ _).trans ((Dg.rows ε H₃.index).coefficient_fixed σ))
    · refine (F₁.lift A₃.u (b₃.dual hb)).block sD₀ _ ?_ (funext fun _ => H₃.odd.neg_one_zpow)
      intro t
      rw [pD.coroot,(C.highest_norms hb H₃.index.val).1]
      exact (A₃.duals.constant _ (t ^ H₃.n)).symm
  · intro hm hx hz
    let b₃ := WallPairs.ofMultiple hb ((Dg.rows_multiple ε hb ha H₃.index).mp hm)
    obtain ⟨F₀⟩ := H₃.geo.corner b₃ hx
    obtain ⟨F₁⟩ := H₃.dual.folded b₃ hz
    obtain ⟨scale,hscale⟩ := unit_power zero_lt_two (FoldedLift.twoUnit ℂ)
    let k := PinnedArgument.exponent (Dg.rows ε H₃.index).multiple
    refine ⟨A₃.cube H₃.direction hb b₃ H₃.w rfl H₃.actionL H₃.scalarL H₃.twistL H₃.pull
      ((MonoidHom.id F₂) ^ H₃.mL) H₃.powersL.root (powers _ _ k) scale hscale ?_ ?_⟩
    · refine (F₀.lift A₃.g (b₃.geometric hb)).block H₃.scalarG _ ?_
        (funext fun _ => (PinnedArgument.odd _).neg_one_zpow)
      intro t
      rw [H₃.powersG.coroot,(C.highest_norms hb H₃.index.val).2]
      exact (A₃.geo.constant _ (t ^ k)).symm
    · exact (F₁.lift (b₃.dual hb)).positive hb H₃.twistD sD₀ hD
        (C.wall_coweight hb _) (C.wall_weight hb _) (b₃.reflect_root hb)
        ((MonoidHom.id ℂˣ) ^ H₃.mL) pD.root (fun _ => rfl)

include H₃ in
theorem test [IsAlgClosed Ω] (hv : r.HasValues ε t.ν) :
    ReflectionTest B₃.duality.cup h (x.input z hb ha hv hd).fill (z.input x hb ha hv hd).fill :=
  H₃.direction.test hb ha hv hd B₃ (H₃.blocks ha hd B₃)

end Wall
end PairTori
end Direction
end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
