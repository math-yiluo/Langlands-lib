import Langlands.Endoscopy.GenericIntertwining.ClassicalLeviParameter
import Langlands.Endoscopy.GenericIntertwining.PadicParameterRealization

/-! # General linear occurrences in the split symplectic and odd orthogonal Levis -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter Classification
open EvenOrthogonal (Cuts)
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

universe u uP uA v w i g r o a y z

/-- The positive standard axis of column `j` of the block ending at `k`. -/
def GLBlocks.slot {n : ℕ} (c : Cuts n) (k : c.ends) (j : Fin (c.width k)) : Fin n :=
  ⟨c.start k + j, by have := SplitBC.start_add_width_le c k; omega⟩

/-- At the chosen preimage of minus one, the coordinates of the GL parameters
on the positive standard axes give all nonzero block occurrences. -/
def SplitBCOccurrencesStatement : Prop :=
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
  ∀ t : Lattice n →+ Additive ℂˣ,
    (∀ (k : c.ends) (i : Fin n), c.start k ≤ i.val → i.val < k.val →
      GLBlocks.Coordinates t (∑ j, axis (GLBlocks.slot c k j))
        ((X (restrict (BC.level b c) (axis i))).2.val (baseWeilEquiv F w, 1))) →
    GLBlocks.Occurs.{u,uP,uA,u,u,u,y} p (BC.level b c) F.Carrier (BC.frame F b n)
      (SplitBC.standardParabolic (b := b) F c) t π

end Langlands.Endoscopy.GenericIntertwining
