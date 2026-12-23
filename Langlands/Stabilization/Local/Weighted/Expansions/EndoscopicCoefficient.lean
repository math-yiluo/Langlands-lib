import Langlands.Stabilization.Local.Weighted.Expansions.DiagramRoots
import Langlands.Stabilization.Local.Weighted.Expansions.StableRow
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # Endoscopic logarithmic coefficients -/

noncomputable section
open Classical Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z

variable {A B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I K : Type} [Fintype I] [Fintype K]

/-- Matching of the two semisimple fibres and split components for one
relevant elliptic Levi datum. -/
structure CoefficientTransfer (p : Filter A.Index) (L : WeightedTransfer A W)
    (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (I K : Type) [Fintype I] [Fintype K] where
  elliptic : L.datum.IsElliptic
  p' : Filter L.target.Index
  s : L.target.Index → L.target.Index →₀ ℂ
  nearRows : RowsNear L.rows p p'
  detects : Detects L.target p' L.rows.regular
  M : K → I → ℤ
  inj : Function.Injective (integralPull M)
  e : Germ (atOne F K) ℂ ≃ₗ[ℂ] Germ (atOne F I) ℂ
  pull : ∀ f, e (germ F K f) = germ F I (f ∘ torusMap M)

variable {p : Filter A.Index} {L : WeightedTransfer A W} (X : CoefficientTransfer p L F I K)

namespace CoefficientTransfer

/-- Transfer on the semisimple fibre, with stability required at the source. -/
def fibre : stableFibre X.p' X.s →ₗ[ℂ] geometricAt A p :=
  (L.transfer.dualMap.comp (stableFibre X.p' X.s).subtype).codRestrict _ fun δ => by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro f hf
    exact (Submodule.mem_dualAnnihilator δ.val).mp δ.property.1 _
      (X.nearRows.transfer_vanishing L.isTransfer X.detects hf)

variable (r : B.Q →ₗ[ℂ] A.Q) (E : WeightedTransfer B W)
  (r' : E.target.Q →ₗ[ℂ] L.target.Q)

/-- Commutation with restriction on tests, modulo tests annihilated by the
stable geometric fibre. -/
def Commutes : Prop :=
  ∀ f, L.transfer (r f) - r' (E.transfer f) ∈ vanishing L.target X.p' ⊔ stableKernel L.target X.s

/-- The map called transfer on the two induction quotients in II.3.8. -/
def quotient (h : X.Commutes r E r') :
    (stableFibre X.p' X.s ⧸ stableAnn X.p' X.s r') →ₗ[ℂ]
      (geometricAt A p ⧸ orbitalAnn p r) :=
  (stableAnn X.p' X.s r').mapQ (orbitalAnn p r) X.fibre fun δ hδ => by
    have hmem : δ.val ∈ (vanishing L.target X.p' ⊔ stableKernel L.target X.s).dualAnnihilator := by
      rw [Submodule.dualAnnihilator_sup_eq]
      exact δ.property
    change (orbitalTest X.p' r').flip (forgetStable X.p' X.s δ) = 0 at hδ
    change (orbitalTest p r).flip (X.fibre δ) = 0
    apply LinearMap.ext
    intro f
    change δ.val (L.transfer (r f)) = 0
    have he := (Submodule.mem_dualAnnihilator _).mp hmem _ (h f)
    rw [map_sub, sub_eq_zero] at he
    exact he.trans (LinearMap.congr_fun hδ (E.transfer f))

end CoefficientTransfer

/-- One Levi's nonexceptional sum in II.3.8. The index type runs over the
elliptic parameters, and `smaller` consists of the stable lifts supplied
by the lower steps of the induction. -/
structure EndoscopicRow (X : CoefficientTransfer p L F I K) (N : ℕ) where
  B : Tests.{u,v}
  r : B.Q →ₗ[ℂ] A.Q
  S : Finset (I → ℤ)
  n : ℕ
  U : Type x
  [finiteU : Fintype U]
  E : U → WeightedTransfer B W
  elliptic : ∀ i, (E i).datum.IsElliptic
  r' : ∀ i, (E i).target.Q →ₗ[ℂ] L.target.Q
  square : ∀ i, X.Commutes r (E i) (r' i)
  S' : U → Finset (K → ℤ)
  classMap : ∀ i J', J' ∈ classes (S' i) n → J'.map (integralPull X.M) ∈ classes S n
  hU : ∀ i J', J' ∈ classes (S' i) n →
    (rationalU F N (S' i) n J').map X.e.toLinearMap ≤ rationalU F N S n (J'.map (integralPull X.M))
  smaller : ∀ i J', J' ∈ classes (S' i) n → stableFibre X.p' X.s →ₗ[ℂ]
    rationalU F N (S' i) n J' ⊗[ℂ] (stableFibre X.p' X.s ⧸ stableAnn X.p' X.s (r' i))

attribute [instance] EndoscopicRow.finiteU

variable {X : CoefficientTransfer p L F I K} {N : ℕ} (R : EndoscopicRow.{u,v,w,x,y} X N)

namespace EndoscopicRow

/-- Classes above a fixed lattice for an elliptic parameter. -/
def above (i : R.U) (J : Submodule ℤ (I → ℤ)) :=
  (classes (R.S' i) R.n).filter (fun J' => J'.map (integralPull X.M) = J)

/-- Pullback of a class germ along the split isogeny. -/
def pull (i : R.U) (J : Submodule ℤ (I → ℤ)) (J' : R.above i J) :
    rationalU F N (R.S' i) R.n J'.val →ₗ[ℂ] rationalU F N R.S R.n J :=
  (X.e.toLinearMap.comp (rationalU F N (R.S' i) R.n J'.val).subtype).codRestrict _ fun g => by
    obtain ⟨hJ', h⟩ := Finset.mem_filter.mp J'.property
    have hmap := R.hU i _ hJ'
    rw [h] at hmap
    exact hmap (Submodule.mem_map.mpr ⟨_, g.property, rfl⟩)

/-- Pull back the logarithmic factor and transfer the stable quotient factor. -/
def term (i : R.U) (J : Submodule ℤ (I → ℤ)) (J' : R.above i J) :
    stableFibre X.p' X.s →ₗ[ℂ] rationalU F N R.S R.n J ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p R.r) :=
  (TensorProduct.map (R.pull i J J') (X.quotient R.r (R.E i) (R.r' i) (R.square i))).comp
    (R.smaller i J'.val (Finset.mem_filter.mp J'.property).1)

end EndoscopicRow

/-- The sum in II.3.8, outside the quasi-split inner identity case. -/
def rhoEndoscopicJ (J : Submodule ℤ (I → ℤ)) : stableFibre X.p' X.s →ₗ[ℂ]
    rationalU F N R.S R.n J ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p R.r) :=
  ∑ i, matrixEndoscopicFactor L.datum (R.E i).datum • ∑ J' : R.above i J, R.term i J J'

/-- The quasi-split inner identity case of II.3.8. The identity summand is
inserted in the ordinary quotient, without first requiring a stable lift. -/
def rhoIdentityJ {s : A.Index → A.Index →₀ ℂ} (D : StableRow.{u,v,w,x,y,z} p s F N I W)
    (J : Submodule ℤ (I → ℤ)) : stableFibre p s →ₗ[ℂ]
    rationalU F N D.S D.n J ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p D.r) :=
  D.sigma J + ∑ i, endoscopicFactor (D.E i).datum.IsElliptic 1 (matrixCenterIndex (D.E i).datum) •
    D.projected i J

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.rhoEndoscopicJ
#check Langlands.Stabilization.Local.Weighted.Expansions.rhoIdentityJ
