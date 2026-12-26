import Langlands.Stabilization.Geometric.Descent.BasisTransport
import Langlands.Stabilization.Geometric.Descent.InvariantTermConstruction
import Langlands.Stabilization.Geometric.GeometricForms
import Langlands.Stabilization.Geometric.LeviRearrangement

/-! # Paired noninvariant expansions for the invariant coefficient comparison -/

noncomputable section

open CategoryTheory Langlands.Global
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}

/-- The two settings of the noninvariant expansion at one Levi, including
the preimage of the central torus and the pullback on the height domains. -/
structure CentralTracePair (F : Type) [Field F] [NumberField F] (S : Finset (Place F)) where
  G : GlobalKGroup F
  H : GlobalKGroup F
  q : GlobalCentralExtension H G
  Z : GlobalCentralTorus G
  Y : GlobalCentralTorus H
  torus : Y.Z.toGrp ⟶ Z.Z.toGrp
  preimage : ∀ i, IsPullback (Y.embed i) torus (q.map i) (Z.embed (q.index i))
  ζ : Z.Character
  ξ : Y.Character
  character : ξ = ζ.comap (Z := Y) torus
  T : GeometricTests ζ S
  U : GeometricTests ξ S
  D : DistributionBasis ζ S T
  E : DistributionBasis ξ S U
  P : BasisTransport D E
  height : ∀ x : Y.Domain S, q.pointsAt S x.1 x.2.val ∈ Z.domain S (q.indicesAt S x.1)
  pullback : ∀ (f : T.space) (x : Y.Domain S), (P.test f).val x =
    f.val ⟨q.indicesAt S x.1, q.pointsAt S x.1 x.2.val, height x⟩
  C : CoefficientFamilies.{0,0,0,0} D
  B : CoefficientFamilies.{0,0,0,0} E
  J : T.space →ₗ[ℂ] ℂ
  J' : U.space →ₗ[ℂ] ℂ

namespace CentralTracePair

variable (A : CentralTracePair F S)

/-- Support, variation and index conditions used to recover the ordinary
coefficients. Only reflection of admissibility is needed for zero extension. -/
def Extraction : Prop :=
  A.D.FiniteOnSupports (A.C.invariantBlocks elliptic) ∧
  A.E.FiniteOnSupports (A.B.invariantBlocks elliptic) ∧
  A.ζ.WeylConstant S ∧ A.D.LocalVariation elliptic ∧
  (∀ a, A.C.aEll a ≠ 0 → A.D.admissibleΓ a) ∧
  (∀ a, A.B.aEll a ≠ 0 → A.E.admissibleΓ a) ∧
  ∀ a, A.E.admissibleΓ (A.P.invariant a) → A.D.admissibleΓ a

/-- The induction parameter for the ordinary invariant comparison. -/
def dim : ℕ := (A.G.component A.G.nonempty.some).derivedDimension

/-- The equality needed after cancellation of all proper Levi terms. -/
def InvariantIdentity : Prop :=
  ∀ f ∈ A.T.adm, A.C.invariantForm elliptic f = A.B.invariantForm elliptic (A.P.test f)

theorem extract (h : A.Extraction) (hI : A.InvariantIdentity) (a : A.D.Γ) :
    A.C.aEll a = A.B.aEll (A.P.invariant a) := by
  obtain ⟨hl, hr, hw, hv, ha, hb, hrfl⟩ := h
  by_cases he : A.D.admissibleΓ a
  · obtain ⟨p, i⟩ := a
    have hp := ((localization A.D).2.2 hw).1 _ |>.mp he
    have eq := A.P.compare hw hv hl hr hI p hp
    have hc := A.P.repr_A p (A.B.invariantBlocks elliptic (A.P.part p)) i
    rw [← eq, CoefficientFamilies.invariantBlocks, CoefficientFamilies.invariantBlocks,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hc
    exact hc
  have hz : A.C.aEll a = 0 := by_contra fun hn => he (ha a hn)
  exact hz.trans (by_contra fun hn => he (hrfl a (hb _ (Ne.symm hn))))

end CentralTracePair

/-- One matched pair of proper Levi subgroups. The square of embeddings
and extension maps commutes componentwise. `J` and `J'` are the two
weighted orbital integral families on ambient tests. -/
structure TraceLevi (A B : CentralTracePair F S) where
  down : GlobalLeviEmbedding B.G A.G
  up : GlobalLeviEmbedding B.H A.H
  index : ∀ i, A.q.index (up.index i) = down.index (B.q.index i)
  square : ∀ i, up.map i ≫ A.q.map (up.index i) ≫
    eqToHom (congrArg (fun j => (A.G.component j).G) (index i)) =
    B.q.map i ≫ down.map (B.q.index i)
  center : down.Center A.Z B.Z
  center' : up.Center A.Y B.Y
  character : center.RespectsCharacter A.ζ B.ζ
  character' : center'.RespectsCharacter A.ξ B.ξ
  proper : ∀ i j, (B.G.component i).derivedDimension < (A.G.component j).derivedDimension
  proper' : ∀ i j, (B.H.component i).derivedDimension < (A.H.component j).derivedDimension
  W : LeviWeylAction.{0}
  W' : LeviWeylAction.{0}
  ambientWeyl : W.levis.group ≃* W'.levis.group
  leviWeyl : W.project.ker ≃* W'.project.ker
  J : B.D.Γ → A.T.space →ₗ[ℂ] ℂ
  J' : B.E.Γ → A.U.space →ₗ[ℂ] ℂ

namespace TraceLevi

variable {A B : CentralTracePair F S} (L : TraceLevi A B)

include L in
theorem dim_lt : B.dim < A.dim := L.proper _ _

theorem ratio : L.W.ratio = L.W'.ratio := by
  rw [LeviWeylAction.ratio, LeviWeylAction.ratio, Nat.card_congr L.leviWeyl.toEquiv,
    Nat.card_congr L.ambientWeyl.toEquiv]

def term (f : A.T.space) (a : B.D.Γ) : ℂ := B.C.aEll a * L.J a f

def term' (f : A.U.space) (a : B.E.Γ) : ℂ := B.B.aEll a * L.J' a f

theorem compare (h : ∀ a, B.C.aEll a = B.B.aEll (B.P.invariant a))
    (f : A.T.space) (hJ : ∀ a, L.J a f = L.J' (B.P.invariant a) (A.P.test f)) :
    L.W.ratio * ∑ᶠ a, L.term f a =
      L.W'.ratio * ∑ᶠ a, L.term' (A.P.test f) a := by
  rw [L.ratio]
  apply congrArg (L.W'.ratio * ·)
  apply finsum_eq_of_bijective B.P.invariant B.P.invariant.bijective
  exact fun a => congrArg₂ (· * ·) (h a) (hJ a)

end TraceLevi

/-- A family closed under the proper Levi terms of both expansions, at
the same finite set of places throughout. The full term is separate. -/
structure LeviTraceSystem (F : Type) [Field F] [NumberField F] (S : Finset (Place F)) where
  Index : Type 1
  pair : Index → CentralTracePair F S
  Proper : Index → Type
  [finite : ∀ i, Finite (Proper i)]
  next : ∀ i, Proper i → Index
  levi : ∀ i m, TraceLevi (pair i) (pair (next i m))

namespace LeviTraceSystem

variable (L : LeviTraceSystem F S)

/-- The two noninvariant geometric expansions at `V = S` with their
full-group terms expressed as invariant elliptic forms. -/
def Expansions : Prop :=
  ∀ i, (∀ f ∈ (L.pair i).T.adm,
    (∀ m, (Function.support ((L.levi i m).term f)).Finite) ∧
    (L.pair i).J f = (L.pair i).C.invariantForm elliptic f +
      ∑ᶠ m, (L.levi i m).W.ratio * ∑ᶠ a, (L.levi i m).term f a) ∧
    ∀ f ∈ (L.pair i).U.adm,
    (∀ m, (Function.support ((L.levi i m).term' f)).Finite) ∧
    (L.pair i).J' f = (L.pair i).B.invariantForm elliptic f +
      ∑ᶠ m, (L.levi i m).W'.ratio * ∑ᶠ a, (L.levi i m).term' f a

/-- The input from comparison of the original truncated distributions. -/
def KernelIdentity : Prop :=
  ∀ i, ∀ f ∈ (L.pair i).T.adm, (L.pair i).J f = (L.pair i).J' ((L.pair i).P.test f)

/-- The weighted orbital integral identity for every proper Levi and every
ordinary basis vector on that Levi. -/
def WeightedIdentity : Prop :=
  ∀ i m, ∀ f ∈ (L.pair i).T.adm, ∀ a, (L.levi i m).J a f =
    (L.levi i m).J' ((L.pair (L.next i m)).P.invariant a) ((L.pair i).P.test f)

end LeviTraceSystem
end Langlands.Stabilization.Geometric.Descent
