import Langlands.Endoscopy.GenericIntertwining.ClassicalTensorGenerators
import Langlands.Endoscopy.GenericIntertwining.ClassicalLeviParameter
import Langlands.Endoscopy.Classical.TitsUnitary

/-! # The central action of the general linear factors of a unitary Levi -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits Correspondence Weil.Local Parameter GLNormalization CentralBlocks GLBlocks
open EvenOrthogonal (Cuts)
open SplitBC (Family size blockPos)
open QuasiSplitUnitary
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v uP uA d z t l

/-- A common Weil lift of minus one and diagonal coordinates on the
initial blocks determine the action of every split central cocharacter
at minus one on the actual tensor inducing model. -/
def UnitaryCentralScalarStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    [Algebra F.Carrier E.Carrier] [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    [IsScalarTower (Padic p) F.Carrier E.Carrier] (b : Family) {n : ℕ} (c : Cuts n)
    {B : Type l} [Field B] [Algebra B E.Carrier]
    (h : (Unitary.frame F E b n).Realizes (Unitary.level b c) (standardParabolic F E b c) B)
    (cGL : FullMap.{v,uP,uA} E), IsFullCorrespondence E cGL →
  ∀ {V : Type d} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic F E b c).M V)
    {W : c.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) E.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (points F E b (n - c.last)) U), IsInducingModel F E b c π τ σ →
  ∀ {D : Type t} [Group D] [TopologicalSpace D] (f : localWeilGroup E →* D)
    (r : ReciprocityCandidate E) (w : localWeilGroup E), reciprocityHom E r w = -1 →
  ∀ T : Lattice (size b n) →+ Additive ℂˣ,
    (∀ (k : c.ends) (i : Fin (c.width k)), ∃ φ : LRep .nonarchimedean D (c.width k),
      IsGLParameterOf E (artinMap E cGL) (c.widthPNat k) f φ (τ k) ∧
      Coordinates T (block (Unitary.level b c) (blockPos b c k i)) (φ.val (f w,1))) →
    ∀ (y : (Unitary.level b c).splitCenter) v,
      π (Frame.eval h y (-1)) v = ((T y.val).toMul : ℂ) • v

end Langlands.Endoscopy.GenericIntertwining
