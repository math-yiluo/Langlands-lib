import Langlands.Endoscopy.TransferFactor.AdelicOrbitStatement
import Langlands.Endoscopy.TransferFactor.AdelicPairingStatement
import Langlands.Endoscopy.TransferFactor.Global

/-! # Independence and normalization of the adelic factor -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.LocalDuality
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Data

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe v w

variable {F : Type} [Field F] [NumberField F]
    {G G₀ H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G₀.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G₀.X.hom] [LocallyOfFiniteType H.X.hom]
    {W : Type v} [Group W] [TopologicalSpace W]
    {Wv : Places F → Type w} [∀ v, Group (Wv v)] [∀ v, TopologicalSpace (Wv v)]
    (p : LiftedTwist F G G₀) (E : TransferData F G₀ H W Wv)

local notation "K" => AlgebraicClosure F

/-- Global torus duality on the image of the kernel in Kottwitz (6.6.1).
Only annihilation by locally liftable points is needed. -/
def TorusVariationVanishingStatement : Prop :=
  ∀ {k : Type} [Field k] [NumberField k] {J : GroupScheme (Spec (CommRingCat.of k))}
    (a : AlgebraicFundamentalGroup.Choice k J), IsConnectedReductive J →
    ∀ y : TorusAdeleH1 k a.scTorus, IsTorusVariation a y →
      ∀ κ : kottwitzGroup a, HasAdelicTorusValue k a.scTorus y κ.val 1

/-- Stable conjugacy of strongly regular rational elements, tested over the
algebraic closure. -/
def Stable (γH γH' : Lie.AffinePoints H F) : Prop :=
  IsConj (GaloisPoint.extend F K H γH) (GaloisPoint.extend F K H γH')

/-- A dual torus embedding for the specified rational image. -/
abbrev DualImage {γH : Lie.AffinePoints H F} (c : TorusImage E γH) :=
  DualTorusEmbedding E.D.datum ((p.choice c.a).lattice K)

/-- The geometric and dual torus data needed for comparing strong images.
The last condition matches restrictions on cocharacters along conjugation. -/
structure IsRealization : Prop where
  twist : IsAdelicTwist p
  orbit : ∀ {γH} (c : TorusImage E γH), c.Strong → OrbitGeometry p c.a c.image
  dual : ∀ {γH} (c : TorusImage E γH), c.Strong → ∃ e : DualImage p E c, c.IsDual e
  liftable : ∀ {γH} (c : TorusImage E γH), c.Strong → ∀ e : DualImage p E c, c.IsDual e →
    ∃ κ : kottwitzGroup (p.choice c.a), κ.val.val = scRestriction F K (p.choice c.a) e.sT
  transport : ∀ {γH γH'} (c : TorusImage E γH) (c' : TorusImage E γH'),
    c.Strong → c'.Strong → Stable γH γH' →
    ∀ (e : DualImage p E c) (e' : DualImage p E c'), c.IsDual e → c'.IsDual e' →
    ∀ (κ : fixedDual (geometricAction F (p.choice c.a).scTorus))
      (κ' : fixedDual (geometricAction F (p.choice c'.a).scTorus)),
    κ.val = scRestriction F K (p.choice c.a) e.sT →
    κ'.val = scRestriction F K (p.choice c'.a) e'.sT →
    ∃ r : OrbitTransport p c.a c.image c'.a c'.image, PullsBack r.e.hom κ' κ

/-- LS Lemma 6.3.B and the properties following the definition of `Δ_𝔸`.
The last assertion is on the adelic image locus, with no reference supplied. -/
def AdelicIndependenceStatement : Prop :=
  GlobalTorusTateNakayamaStatement → AdelicTorusNaturalityStatement →
  TorusVariationVanishingStatement → AdelicOrbitStatement →
  ∀ {k : Type} [Field k] [NumberField k]
    {J J₀ H' : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom J₀.X.hom] [IsAffineHom H'.X.hom]
    [LocallyOfFiniteType J₀.X.hom] [LocallyOfFiniteType H'.X.hom]
    {V : Type v} [Group V] [TopologicalSpace V]
    {Vv : Places k → Type w} [∀ v, Group (Vv v)] [∀ v, TopologicalSpace (Vv v)]
    (P : LiftedTwist k J J₀) (D : TransferData k J₀ H' V Vv), IsRealization P D →
    (∀ γH δ, IsAdelicImage P D γH δ → ∃! z, HasDValue P D γH δ z) ∧
    (∀ γH γH' δ, Stable γH γH' → IsAdelicImage P D γH δ → IsAdelicImage P D γH' δ →
      d P D γH δ = d P D γH' δ ∧ deltaA P D γH δ = deltaA P D γH' δ) ∧
    (∀ γH δ δ', IsConj δ δ' → d P D γH δ = d P D γH δ' ∧ deltaA P D γH δ = deltaA P D γH δ') ∧
    (∀ r : Reference P D, d P D r.γH (diagonal k J r.γG) = 1) ∧
    (∀ (r : Reference P D) γH δ, deltaA P D γH δ = deltaWith P D r γH δ) ∧
    ∀ γH δ, IsAdelicImage P D γH δ → MeetsRational δ → deltaA P D γH δ = 1

end Langlands.Endoscopy.TransferFactor.Global
