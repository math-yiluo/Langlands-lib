import Langlands.Stabilization.Geometric.LeviLevelComparison
import Langlands.Stabilization.Geometric.UnramifiedGroupTransfer

/-! # Corollary 8.2 on the proper data in (10.12) -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- The singleton extension and local splitting data for `M = G`. -/
structure UnramifiedLeviSystem.GroupRow (X : UnramifiedLeviSystem.{r,u,r}) where
  p : X.Pair
  m : X.Datum p
  e : X.Ext p m
  unique : ∀ a, a = e
  weight : X.coeff p m e = 1
  inner : ∀ (h : X.QuasiSplit (X.target p m e)) (a : X.Ext _ (X.trivial _ h)), a = X.self _ h
  localModel : X.LocalModel.{r,u,r,u,u,u} p m

namespace CoefficientCase.Enlargement

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    (Y : A.Enlargement S) (u : Y.P.tests) (f : A.T.space)
    (g : ∀ e, (A.C.proper.aux e).tests.space) (X : UnramifiedLeviSystem.{r,u,r})

/-- The two identifications with (8.1) and compatibility of images of
stable products, for a datum already defined at `V`. -/
structure UnitProducts {e : A.C.proper.reps.Index} {e' : Y.C.proper.reps.Index}
    (Q : Y.AuxiliaryEnlargement e e') where
  R : X.GroupRow
  good : X.Unramified (X.target R.p R.m R.e)
  ell : Q.I.Stable → Y.I.Stable
  classes : ↥Q.I.stableClasses → X.datumClasses R.p R.m
  source : ∀ l, Y.I.stableUnramifiedOrbital u (ell l.val) =
    X.transferred R.p (X.image R.p R.m (classes l))
  target : ∀ l, Q.I.stableUnramifiedOrbital Q.unit l.val =
    X.transferred _ (X.stableIncl _ (X.transport R.p R.m R.e (classes l)))
  image : ∀ (d : ↥(A.C.proper.aux e).basis.Δ) (l : ↥Q.I.stableClasses)
    (hd : Q.I.productE d.val l.val ∈ Q.D.Δ),
    (Y.C.proper.aux e').image (Q.transport ⟨_, hd⟩) =
      ((A.C.proper.aux e).image d).map fun a => Y.I.productE a (ell l.val)

/-- Product support and local data for all the proper elliptic data on `S`.
For a new datum it suffices to identify the bounded factor of each product
image with a ramified row. -/
structure TransferProducts where
  σ : A.C.proper.reps.Index ↪ Y.C.proper.reps.Index
  Q : ∀ e, Y.AuxiliaryEnlargement e (σ e)
  weight : ∀ e, (Y.C.proper.aux (σ e)).weight = (A.C.proper.aux e).weight
  rows : ∀ e, Y.UnitProducts u X (Q e)
  support : ∀ e (x : ↥(Q e).D.Δ),
    (∃ d ∈ (A.C.proper.aux e).basis.Δ, ∃ l ∈ (Q e).I.stableClasses,
      (Q e).I.productE d l = x.val) ∨
    ((Q e).D.endoscopic x.val ((Q e).P.tensor (g e) (Q e).unit) = 0 ∧
      ((Y.C.proper.aux (σ e)).image ((Q e).transport x)).elim 0
        (fun a => Y.D.endoscopic a (Y.P.tensor f u)) = 0)
  excluded : ∀ e', e' ∉ Set.range σ → ∀ x : ↥(Y.C.proper.aux e').basis.Δ, ∀ a,
    (Y.C.proper.aux e').image x = some a →
    ((∀ d l, Y.I.productE d l ≠ a) → Y.D.endoscopic a (Y.P.tensor f u) = 0) ∧
    ∀ d l, Y.I.productE d l = a → ∃ R : X.GroupRow, ¬ X.Unramified (X.target R.p R.m R.e) ∧
      ∃ l', Y.I.stableUnramifiedOrbital u l = X.transferred R.p (X.image R.p R.m l')

namespace TransferProducts

variable {Y u f g X} (T : Y.TransferProducts u f g X)

/-- The two cases of transfer of a test tensored with the unit. -/
def UnitTransfer : Prop :=
  (∀ e (x : ↥(T.Q e).D.Δ), (T.Q e).D.endoscopic x.val ((T.Q e).P.tensor (g e) (T.Q e).unit) =
    ((Y.C.proper.aux (T.σ e)).image ((T.Q e).transport x)).elim 0
      fun d => Y.D.endoscopic d (Y.P.tensor f u)) ∧
  ∀ e', e' ∉ Set.range T.σ → ∀ x : ↥(Y.C.proper.aux e').basis.Δ,
    ((Y.C.proper.aux e').image x).elim 0 (fun d => Y.D.endoscopic d (Y.P.tensor f u)) = 0

/-- Use matching representatives on `S`, keeping the original family `g` fixed. -/
def complete (ht : T.UnitTransfer) (ho : A.C.FormSupport .orbital)
    (he : Y.C.FormSupport .elliptic) (hv : A.C.proper.Matches) (hs : Y.C.proper.Matches)
    (hg : ∀ e, (A.C.proper.aux e).Match f (g e)) : Y.LevelTransfers u f where
  original := ho
  enlarged := he
  matchesV := hv
  matchesS := hs
  g := g
  gS e := ((hs e).1.1 (Y.P.tensor f u)).choose
  matchV := hg
  matchS e := ((hs e).1.1 (Y.P.tensor f u)).choose_spec
  σ := T.σ
  Q := T.Q
  weight := T.weight
  unit := ht.1
  products e x hx := (T.support e ⟨x, hx⟩).imp_right And.left
  outside := ht.2

end TransferProducts
end CoefficientCase.Enlargement

/-- Apply the `M = G` case of (8.2) to all product images, using only the
stable subtypes on which the proper transfer maps are defined. -/
def LevelUnitTransferStatement : Prop :=
  UnramifiedGroupTransferStatement.{r,u,r,u,u,u} →
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}
    {Y : A.Enlargement S} {u : Y.P.tests} {f : A.T.space}
    {g : ∀ e, (A.C.proper.aux e).tests.space} {X : UnramifiedLeviSystem.{r,u,r}}
    (T : Y.TransferProducts u f g X), A.C.proper.Matches →
    (∀ e, (A.C.proper.aux e).Match f (g e)) → T.UnitTransfer

end Langlands.Stabilization.Geometric
