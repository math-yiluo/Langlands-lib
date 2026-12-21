import Langlands.Endoscopy.Classification.LocalPrincipalGeometricInduction

namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer
universe u g r b d

variable {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
  {θ : MulAut G.X} {τ : MulAut M.X}

/-- On a locus of matching pairs, multiplying both entries by specified
central elements preserves the individual root contributions and induces
the same pairing on each pair of consecutive translates. -/
structure CentralTranslation (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (S : Row M N τ) (z : Subgroup.center M.X)
    (w : Subgroup.center N.X) (χ : ℂˣ) where
  locus : Set (M.X × N.X)
  step : locus → locus
  action : ∀ x, (step x).val = (z.val * x.val.1, w.val * x.val.2)
  target : S.target
  start : S.source → locus
  initial : ∀ x, (start x).val = (x.val.point, target.val.point)
  data : Bifactor F locus
  factor : locus → ℂˣ
  relative : data.IsFactor factor
  normalized : ∀ i, factor (start i) = S.factor i.val
  roots : ∀ x, ∃ e : (data.roots x).Orbit ≃ (data.roots (step x)).Orbit,
    ∀ j, ((data.roots x).term j).value = ((data.roots (step x)).term (e j)).value
  central : PairingTerm F
  scalar : central.deltaImp = χ
  cycles : ∀ x, Bifactor.PairingRestriction central (data.cycles (step x) x)

/-- Compare the translated Levi pairs to the ambient row through root and
pairing restriction and a single common normalization at the translated level. -/
def Row.TranslatedFactors (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (R : Row G H θ) (S : Row M N τ) (ι : S.source → R.source)
    (z : Subgroup.center M.X) (w : Subgroup.center N.X) (χ : ℂˣ) (n : ℕ) : Prop :=
  ∃ (C : CentralTranslation F S z w χ) (B : Bifactor F R.source),
    let f := fun i => C.step^[n] (C.start i)
    B.IsFactor (fun y => R.factor y.val) ∧
    (∀ i, Bifactor.RootRestriction (C.data.roots (f i)) (B.roots (ι i))) ∧
    (∀ i j, Bifactor.PairingRestriction (C.data.cycles (f i) (f j)) (B.cycles (ι i) (ι j))) ∧
    (S.source.Nonempty → ∃ i, C.factor (f i) = R.factor (ι i).val)

/-- Scalar law for the central translates used in Jacquet descent. -/
def TranslatedFactorsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
    {θ : MulAut G.X} {τ : MulAut M.X} {R : Row G H θ} {S : Row M N τ} {ι : S.source → R.source}
    {z : Subgroup.center M.X} {w : Subgroup.center N.X} {χ : ℂˣ} {n : ℕ},
    R.TranslatedFactors F S ι z w χ n →
    ∀ y : S.source, R.factor (ι y).val = χ ^ n * S.factor y.val

end Langlands.Endoscopy.Classification.PrincipalCuts
