import Langlands.Endoscopy.Classification.LocalAubertInput
import Langlands.Endoscopy.Classification.LocalAubertTransfer

/-! # Levi data for the compatibility of principal twisted transfer with Aubert duality

The inputs of Xu's proof that twisted transfer commutes with Aubert duality
(B. Xu, Canad. J. Math. 69 (2017), Appendix A, (A.1)–(A.3) and Proposition A.1) in the
principal case, stated on Levi data attached to an actual cut complex
`Y : GLComparison D s H`, and the resulting statement of (A.1). -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Aubert Aubert.ActualCutComplex Aubert.Twisted Langlands.GeneralLinear BaseChange
open MeasureTheory HarmonicAnalysis TwistedAubert AubertFamily
universe u v w i g r o a b d z

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}

namespace GLComparison
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} {x : Key K} {s : B.Swap x}
  {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H)

/-- The twisted trace of the cut operator at the cut `t`, in the coordinates and with the
measure of `cuts`: the unsigned summand of `cuts` at `t`. -/
def cutTerm (t : Cuts x.G.degree) : Twisted D x :=
  letI := H.topology
  letI := H.generalLinearTopologicalGroup x.G.degree
  letI := H.generalLinearT2Space x.G.degree
  letI := H.generalLinearLocallyCompactSpace x.G.degree
  letI := Y.disconnected
  letI := borel (Langlands.GeneralLinear x.G.degree E.Carrier)
  letI : BorelSpace (Langlands.GeneralLinear x.G.degree E.Carrier) := ⟨rfl⟩
  letI := Y.target.symm.isHaarMeasure_map (D.gl x).glGroup.haar
  fun f => twistedDistribution ((D.gl x).glGroup.haar.map Y.target.symm) _ (Y.X.term_admissible t)
    (cutOperator (diagram H (action H Y.X.A))
      (unsigned H Y.X.θ Y.X.A Y.X.T Y.X.ht Y.X.m Y.X.c) t)
    (Hecke.TestFunction.pullback Y.target.toHomeomorph f)

end GLComparison

/-- Levi data for the principal twisted transfer at the key `x`, attached to the cut
complex `Y`. On the side of the group `G` of the packet at `x`: its standard parabolic
subgroups `P'` with `dim A_{P'}`, the operators `Ind_{P'} ∘ Jac_{P'}` on finite virtual
characters, tests on the Levi `M'` of `P'`, constant terms of connected tests and the
characters of the Jacquet modules. On the side of `GL_N ⋊ θ`, for each `θ`-stable cut
(a `θ`-stable standard parabolic `P = MN`): the set `W_G(M) = W_G \ W_{GL_N^θ}(G, M) / W_{M^θ}`
with the map `w ↦ P'_w`, twisted tests on `M^θ`, the twisted constant term, the twisted
character of the Jacquet module of the input, and the matching of twisted tests on `M^θ`
with tests on `M'_w` for the endoscopic datum `(M'_w, ξ_{M'_w})`. -/
structure PrincipalLevis {D : Transfers.{u,v,w,i,g,r,o,a} B} {x : Key K} {s : B.Swap x}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H) where
  /-- The standard parabolic subgroups `P'` of `G`. -/
  Std : Type z
  [finite : Fintype Std]
  [decEq : DecidableEq Std]
  /-- The dimension of the split center `A_{P'}` of the Levi of `P'`. -/
  rank : Std → ℕ
  /-- Normalized parabolic induction composed with the normalized Jacquet module along `P'`,
  on finite virtual characters of `G`. -/
  indJac : Std → (B.S.Irr (B.P x).group →₀ ℂ) →ₗ[ℂ] (B.S.Irr (B.P x).group →₀ ℂ)
  /-- Tests on the Levi `M'` of `P'`. -/
  LeviTest : Std → Type z
  /-- The normalized constant term along `P'` of connected tests. -/
  constant : ∀ m, B.S.ConnectedTest (B.P x).group → LeviTest m
  /-- The character of the normalized Jacquet module along `P'` of a finite virtual
  character of `G`, on tests of `M'`. -/
  jacquet : ∀ m, (B.S.Irr (B.P x).group →₀ ℂ) →ₗ[ℂ] (LeviTest m → ℂ)
  /-- The double coset set `W_G \ W_{GL_N^θ}(G, M) / W_{M^θ}` of the `θ`-stable cut. -/
  Weyl : {t : Cuts x.G.degree // reflect t = t} → Type z
  [weylFinite : ∀ t, Fintype (Weyl t)]
  /-- The standard parabolic `P'_w` of `G` attached to `w`. -/
  target : ∀ t, Weyl t → Std
  /-- Twisted tests on `M^θ` for the `θ`-stable cut. -/
  TwistedTest : {t : Cuts x.G.degree // reflect t = t} → Type z
  /-- The normalized twisted constant term along `P`. -/
  twistedConstant : ∀ t, {f : (D.L x).Coset → ℂ // (D.L x).test f} → TwistedTest t
  /-- The twisted character of the normalized Jacquet module along `P` of the input. -/
  twistedJacquet : ∀ t, TwistedTest t → ℂ
  /-- Matching of twisted tests on `M^θ` with tests on `M'_w`, for the endoscopic datum
  `(M'_w, ξ_{M'_w})` of `M`. -/
  matching : ∀ t (w : Weyl t), TwistedTest t → LeviTest (target t w) → Prop

attribute [instance] PrincipalLevis.finite PrincipalLevis.decEq PrincipalLevis.weylFinite

namespace PrincipalLevis
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} {x : Key K} {s : B.Swap x}
  {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H}

/-- Van Dijk's formula for the cut terms: the twisted trace of `Ind_P Jac_P` of the input at
a twisted test is the twisted character of `Jac_P` of the input at its twisted constant
term. -/
def TwistedInduction (L : PrincipalLevis.{u,v,w,i,g,r,o,a,b,d,z} Y) : Prop :=
  ∀ t f, Y.cutTerm t.val f = L.twistedJacquet t (L.twistedConstant t f)

/-- Van Dijk's formula on `G`: on connected tests, the character of `Ind_{P'} Jac_{P'} v` is
the character of `Jac_{P'} v` at the constant term. -/
def Induction (L : PrincipalLevis.{u,v,w,i,g,r,o,a,b,d,z} Y) : Prop :=
  ∀ m (v : B.S.Irr (B.P x).group →₀ ℂ) (h : B.S.ConnectedTest (B.P x).group),
    B.S.realize _ (L.indJac m v) h.val = L.jacquet m v (L.constant m h)

/-- Descent of the principal matching to Levi subgroups: the twisted constant terms along
`P` of a twisted test and the constant terms along `P'_w` of a matching connected test
match for every `w`. -/
def Descent (L : PrincipalLevis.{u,v,w,i,g,r,o,a,b,d,z} Y) : Prop :=
  ∀ t f h, (D.L x).matching (D.L x).principal f h →
    ∀ w, L.matching t w (L.twistedConstant t f) (L.constant (L.target t w) h)

/-- Xu's compatibility of twisted transfer with Jacquet modules (Xu 2017, Appendix A,
(A.2)–(A.3): `∑_w Tran^{M^θ}_{M'_w} Jac_{P'_w} Θ^H = Jac_P Tran^{G^θ}_H Θ^H`): if the twisted character of
the input is the transfer of `v`, then the twisted character of its Jacquet module along
`P` is the sum over `w` of the transfers of the Jacquet modules of `v` along `P'_w`. -/
def Jacquet (L : PrincipalLevis.{u,v,w,i,g,r,o,a,b,d,z} Y) : Prop :=
  ∀ t (v : B.S.Irr (B.P x).group →₀ ℂ),
    (∀ f h, (D.L x).matching (D.L x).principal f h →
      Y.transport.inputTrace f = B.S.realize _ v h.val) →
    ∀ φ (ψ : ∀ w, L.LeviTest (L.target t w)), (∀ w, L.matching t w φ (ψ w)) →
      L.twistedJacquet t φ = ∑ w, L.jacquet (L.target t w) v (ψ w)

/-- Xu's combinatorial identity (Xu 2017, Appendix A, Proposition A.1): for every standard
parabolic `P'` of `G`,
`∑_P (-1)^{dim (A_P)_θ} #{w : P'_w = P'} = (-1)^{dim A_{P'}}`. The exponent
`#{j ∈ t | j ≤ roots j}` is `dim (A_P)_θ` for the cut `t`. -/
def Signs (L : PrincipalLevis.{u,v,w,i,g,r,o,a,b,d,z} Y) : Prop :=
  ∀ m, ∑ t, (-1 : ℂ) ^ (t.val.filter fun j => j ≤ roots x.G.degree j).card *
      ((Finset.univ.filter fun w : L.Weyl t => L.target t w = m).card : ℂ) =
    (-1 : ℂ) ^ L.rank m

/-- The duality `J` is the Aubert involution `inv_G = ∑_{P'} (-1)^{dim A_{P'}} Ind_{P'} Jac_{P'}`
on connected tests. -/
def Dual (L : PrincipalLevis.{u,v,w,i,g,r,o,a,b,d,z} Y) (J : B.Duality) : Prop :=
  ∀ (v : B.S.Irr (B.P x).group →₀ ℂ) (h : B.S.ConnectedTest (B.P x).group),
    J.realize (B.P x) 0 v h.val = ∑ m, (-1 : ℂ) ^ L.rank m * B.S.realize _ (L.indJac m v) h.val

end PrincipalLevis

/-- Xu's (A.1) in the principal case, from its inputs: for Levi data satisfying van Dijk's
formulas, descent of matching, compatibility with Jacquet modules, the combinatorial
identity, and for a duality given by Aubert's alternating sum, twisted transfer to `GL_N`
commutes with Aubert duality for the input character and the signed sum of the cut terms. -/
def PrincipalXuStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    (D : Transfers.{u,v,w,i,g,r,o,a} B) {x : Key K} {s : B.Swap x} {H : E.TopologicalData}
    (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D s H) (J : B.Duality)
    (L : PrincipalLevis.{u,v,w,i,g,r,o,a,b,d,z} Y),
    L.TwistedInduction → L.Induction → L.Descent → L.Jacquet → L.Signs → L.Dual J →
      D.PrincipalAubert x J Y.transport.inputTrace Y.cuts

end Langlands.Endoscopy.Classification.PacketTable
