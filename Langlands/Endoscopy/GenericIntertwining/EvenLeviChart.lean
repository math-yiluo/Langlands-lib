import Langlands.Endoscopy.GenericIntertwining.EvenChartParameter
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalLeviParameter

/-! # Reading the chart data from the four even orthogonal Levi parameters -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel _root_.Langlands.Endoscopy.Classification
open _root_.Langlands.Endoscopy.ClassicalTits.Even (fullPoints fullM)
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u uP uA v w i g r o a y z q

/-- The block and wing Levi parameters of the special and full even
orthogonal groups give the oriented standard matrices of the flag chart. -/
def EvenLeviChartStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}
    {K : Type q} [Field K] [CharZero K] [Algebra F.Carrier K] (ρ : K) (cGL : FullMap.{u,uP,uA} F)
    (X : Weight (m+1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n),
  (∀ (s : StandardFlag m d) (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (η : Option (Quadratic (localWeilGroup F))) (ψ : (evenIndex (m - s.cuts.last) η).Param)
    (e : ((L.table (evenIndex (m - s.cuts.last) η).extension).group
      ((evenIndex (m - s.cuts.last) η).key ψ)).identity.toSubgroup ≃ₜ* points (m - s.cuts.last) d)
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic F s).M V)
    {W : s.cuts.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : s.cuts.ends, Representation ℂ (GL (Fin (s.cuts.width k)) F.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (points (m - s.cuts.last) d) U),
    IsTemperedBlockLeviParameter F s ρ cGL L η ψ e X π τ σ → EvenBlocks.ChartData F s ρ X) ∧
  (∀ (s : StandardFlag m d) (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F))
    (η : Option (Quadratic (localWeilGroup F))) (ψ : (evenIndex (m - s.cuts.last) η).Param)
    (e : ((L.table (evenIndex (m - s.cuts.last) η).extension).group
      ((evenIndex (m - s.cuts.last) η).key ψ)).X ≃ₜ* fullPoints (m - s.cuts.last) d)
    {V : Type y} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (fullM s) V)
    {W : s.cuts.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : s.cuts.ends, Representation ℂ (GL (Fin (s.cuts.width k)) F.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (fullPoints (m - s.cuts.last) d) U),
    IsTemperedFullBlockLeviParameter F s ρ cGL L η ψ e X π τ σ → EvenBlocks.ChartData F s ρ X) ∧
  (∀ (c : Cuts m) (w : {w : F.Carrier // w ^ 2 = d.val})
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (standardParabolic F (⟨c, some w⟩ : StandardFlag m d)).M V)
    {W : c.finish.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.finish.ends, Representation ℂ (GL (Fin (c.finish.width k)) F.Carrier) (W k)),
    IsTemperedWingLeviParameter F c w ρ cGL X π τ →
      EvenBlocks.ChartData F (⟨c, some w⟩ : StandardFlag m d) ρ X) ∧
  (∀ (c : Cuts m) (w : {w : F.Carrier // w ^ 2 = d.val})
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (fullM (⟨c, some w⟩ : StandardFlag m d)) V)
    {W : c.finish.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.finish.ends, Representation ℂ (GL (Fin (c.finish.width k)) F.Carrier) (W k)),
    IsTemperedFullWingLeviParameter F c w ρ cGL X π τ →
      EvenBlocks.ChartData F (⟨c, some w⟩ : StandardFlag m d) ρ X)

end Langlands.Endoscopy.GenericIntertwining
