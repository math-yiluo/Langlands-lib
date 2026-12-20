import Langlands.Endoscopy.Weighted.PairedLocal

/-! # Compact normalization for a pair of local stable Lie families -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel
universe u
open RootInduction RationalLie

/-- For matched Haar data, express the stable identity in the unique
normalizations giving each largest compact stabilizer subgroup mass one. -/
def LocalCompactStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type*} [Group Γ] [Finite Γ] {A B : BasedDatum} {ψ : Isogeny A B}
    {ρ : CommonAction ψ Γ} {π : UnramifiedQuotient F Γ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}
    (M : LeviPair ρ) (L : StableLieFamily M.levi₁ π e)
    (N : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    {b : RegularParameter π ρ.first M.first} {c : RegularParameter π ρ.second M.second}
    {X : ToralPoint A (SeparableClosure F)} {Y : ToralPoint B (SeparableClosure F)}
    (R : L.Chart b X) (Q : N.Chart c Y)
    {dt : pointMeasure R.T} {du : pointMeasure Q.T} : Prop :=
  GoodPrime ψ (ringChar 𝓀[F]) →
  PairedHaar ψ (L.coordinates R) (N.coordinates Q) dt du → L.Uses R dt → N.Uses Q du →
  (∃! m : ∀ i, (L.data b i).Measures, ∀ i, (m i).Standard) ∧
  (∃! n : ∀ j, (N.data c j).Measures, ∀ j, (n j).Standard) ∧
  ∀ (m : ∀ i, (L.data b i).Measures) (n : ∀ j, (N.data c j).Measures),
    (∀ i, (m i).Standard) → (∀ j, (n j).Standard) → ∀ C : ℂ,
    let a := (torusPositive R.T R.hm.1).relIndex (Plancherel.rationalCommonNormKernel R.T.toGrp)
    let d := (torusPositive Q.T Q.hm.1).relIndex (Plancherel.rationalCommonNormKernel Q.T.toGrp)
    L.stable b = C * N.stable c ↔
    LieSumData.stableValue (trivial M.levi₁).tower (L.data b) m (full M.levi₁) =
      C * ((a : ℂ) / d) *
      LieSumData.stableValue (trivial M.levi₂).tower (N.data c) n (full M.levi₂)

end Langlands.Endoscopy.Weighted
