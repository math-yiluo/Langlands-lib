import Langlands.Endoscopy.GenericIntertwining.SplitBCOccurrences

/-! # Torus coordinates from the standard split Levi parameter -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter
open _root_.Langlands.Endoscopy.Classification
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u uP uA v w i g r o a y z

/-- Prescribe residual coordinates freely and choose the remaining coordinates
from triangular forms of the general linear parameters at the specified Weil element. -/
def SplitBCTorusStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family)
    {n : ℕ} (c : Cuts n) (cGL : FullMap.{u,uP,uA} F), IsFullCorrespondence F cGL →
  ∀ (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (ψ : (b.index (n - c.last) : Classification.Index (Quadratic (localWeilGroup F))).Param)
    (e : ((L.table (b.index (n - c.last)).extension).group
      ((b.index (n - c.last)).key ψ)).X ≃ₜ* SplitBC.points b (n - c.last) F.Carrier)
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
    {V : Type y} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (π : Representation ℂ (SplitBC.standardParabolic (b := b) F c).M V)
    {W : c.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (SplitBC.points b (n - c.last) F.Carrier) U),
    SplitBC.IsTemperedLeviParameter F b c (GLNormalization.artinMap F cGL) L ψ e X π τ σ →
  ∀ (ρ : ReciprocityCandidate F) (w : localWeilGroup F), reciprocityHom F ρ w = -1 →
  ∀ t₀ : Lattice n →+ Additive ℂˣ, ∃ t : Lattice n →+ Additive ℂˣ,
    (∀ i : Fin n, c.last ≤ i.val → t (axis i) = t₀ (axis i)) ∧
    (∀ k : c.ends, ∃ (φ : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (c.width k))
        (C U : ComplexGL (c.width k)),
      (∀ i : Fin n, c.start k ≤ i.val → i.val < k.val →
        X (restrict (BC.level b c) (axis i)) = ⟨_, φ⟩) ∧
      φ.val (baseWeilEquiv F w, 1) = C * U * C⁻¹ ∧ U.val.IsUpperTriangular ∧
      ∀ j, U.val j j = ((t (axis (GLBlocks.slot c k j))).toMul : ℂ)) ∧
    GLBlocks.Occurs.{u,uP,uA,u,u,u,y} p (BC.level b c) F.Carrier (BC.frame F b n)
      (SplitBC.standardParabolic (b := b) F c) t π

end Langlands.Endoscopy.GenericIntertwining
