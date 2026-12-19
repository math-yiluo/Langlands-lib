import Langlands.Endoscopy.Tempered.CompositeFiniteData
import Langlands.Endoscopy.Real.RestrictedTrace

/-! # Global inputs for the nonarchimedean composite identity -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Tempered.CompositeFinite

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Real
open Langlands.Endoscopy.Real.RestrictedTrace NumberField IsDedekindDomain

universe u v w i g r o a s p q t k c ia js rr

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {Dt : B.Transfers.{u,v,w,i,g,r,o,a}} {yp ym : Key K}

/-- The local form pairs at the places of a global comparison: the real places
indexed by `Option A` (`none` is the distinguished real place of the Library's
extraction), and the finite places indexed by `Option S`, where `none` is the
given place `u`, carrying the pinned forms of the composite local data, and `S`
indexes the other retained finite places. -/
def family (L : Local.{u,v,w,i,g,r,o,a,s,p,q,t} B Dt yp ym) {A : Type ia} {S : Type js}
    (d : LocalFormPair.{rr}) (aux : A → LocalFormPair.{rr}) (fin : S → LocalFormPair.{p}) :
    LocalFormFamily.{rr,p} A (Option S) where
  distinguished := d
  auxiliary := aux
  finite o := o.elim L.forms fin

/-- The local identity at a retained finite place `v ≠ u` (Arthur 2013, proof of
Lemma 6.6.3, p. 358). Either the parameter at `v` has infinite centralizer and the
two forms descend along one common linear map of tests to a pair of strictly smaller
degree, where the identity is the smaller-degree input; or the degree is below four
and the identity is the small-case comparison of Arthur's Lemma 6.4.1. -/
inductive RetainedInput (N : ℕ) (P : LocalFormPair.{p}) : Prop
  | descent (Q : LocalFormPair.{p}) (m : ℕ) (smaller : m < N) (T : P.Test →ₗ[ℂ] Q.Test)
      (twisted : P.twisted = Q.twisted.comp T) (stable : P.stable = Q.stable.comp T)
      (lower : Q.twisted = Q.stable)
  | small (degree : N < 4) (identity : P.twisted = P.stable)

/-- Some test has nonzero stable value at every place other than `u`. -/
structure NonzeroTests {A : Type ia} {S : Type js} (d : LocalFormPair.{rr})
    (aux : A → LocalFormPair.{rr}) (fin : S → LocalFormPair.{p}) : Prop where
  distinguished : d.HasNonzeroTest
  auxiliary : ∀ a, (aux a).HasNonzeroTest
  finite : ∀ s, (fin s).HasNonzeroTest

/-- The globalization matches the local data at `u`: the completion of the global
field at `u` is `F`, the series is Arthur's exactly when `E = F`, and the global
composite datum has the degrees of the two keys. -/
structure Globalizes (L : Local.{u,v,w,i,g,r,o,a,s,p,q,t} B Dt yp ym) (P : Setting.{k,c})
    (u : HeightOneSpectrum (𝓞 P.K)) : Prop where
  completion : Nonempty (u.adicCompletion P.K ≃+* L.F)
  series : P.series = .arthur ↔ L.σ = 1
  degree : P.N = yp.G.degree + ym.G.degree
  left : Parameter.GlobalGL.degree P.left = yp.G.degree
  right : Parameter.GlobalGL.degree P.right = ym.G.degree

/-- The composite character identity at a nonarchimedean place in the form of
`CompositeData.ProductIdentity`, from the global inputs of Arthur's Lemma 6.6.3
(Mok, Proposition 7.7.1 in the unitary case). The global comparison of linear forms
(Lemma 5.4.2) enters through the Library's restricted comparison inputs; the pure
tests realize the global test functions as tensors over the places with the pinned
forms at `u`; the other places carry the archimedean identities, the retained
finite identities and nonzero stable tests. -/
def CompositeFiniteReductionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {Dt : B.Transfers.{u,v,w,i,g,r,o,a}} {yp ym : Key K}
    (L : Local.{u,v,w,i,g,r,o,a,s,p,q,t} B Dt yp ym)
    (P : Setting.{k,c}) (D : ComparisonData P) {A : Type ia} {S : Type js}
    [Fintype A] [Fintype S]
    (d : LocalFormPair.{rr}) (aux : A → LocalFormPair.{rr}) (fin : S → LocalFormPair.{p})
    (T : PureTests D (family L d aux fin)),
    Globalizes L P (T.places.retained none) →
    P.Membership → P.ArchTests → D.StableModel → D.Expansion → D.SmallerDegree →
    T.Normalized → T.Factorization → T.Separation →
    (family L d aux fin).RealFormsAgree →
    (∀ s, RetainedInput (yp.G.degree + ym.G.degree) (fin s)) →
    NonzeroTests d aux fin →
    L.toCompositeData.ProductIdentity.{u,v,w,i,g,r,o,a,p}

end Langlands.Endoscopy.Tempered.CompositeFinite
