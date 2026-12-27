import Langlands.Stabilization.Geometric.UnipotentIdentityReturn
import Langlands.Stabilization.Geometric.UnramifiedOrbitalReflection
import Langlands.Stabilization.Geometric.UnramifiedTensorParts
import Langlands.Stabilization.Geometric.UnramifiedProductNormalization
import Langlands.Stabilization.Geometric.UnipotentProductSupport

/-! The identity levels from measured products and support of induction. -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric

open CoefficientCase PlaceProjection OrbitalLevis

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {S : Finset (Place F)} {A : CoefficientCase.{u,v,w,r} F}
    {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}

namespace CoefficientSystem.Resolved

/-- Support, transfer and regular factorization needed at the identity
parts. Membership refers to the enlarged case in the resolved system. -/
structure IdentityBasis (X : C.Resolved) (Y : A.Enlargement S) : Prop where
  member : Y.atLevel ∈ X.cases
  identity : Y.IdentityProducts
  laws : TransferRowsStatement.{u} → ∀ p, A.ζ.IsUnipotentPart S p → Y.ProductLaws p
  tensor : X.HeckeRealization → A ∈ X.cases → TransferRowsStatement.{u} →
    A.G.toMultipleGroup.IsQuasiSplit → Y.StableTensor

namespace RawFamilies

variable (H : X.RawFamilies) (ha : A ∈ X.cases)
    (hc : ConjugacyMeasureStatement.{u}) (hp : UnipotentProductSupportStatement.{u,v,w,r,u})
    {Y : A.Enlargement S} (ht : finiteHecke A.ζ (S \ A.V) ≤ Y.P.tests)
    (M : ∀ k, MeasuredClass k ((Y.P.orbital k).comp (Submodule.inclusion ht)))
    (hd : ∀ d, GlobalCentralTorus.IsGlobalElliptic A.G S d.val → Y.D.orbital d ∉ Y.D.Γunip →
      Y.D.MeasuredOrbit d)

include H ha hc hp M hd in
theorem identity_of_measures : Y.IdentityProducts := by
  intro e hu k hk
  by_contra hn
  obtain ⟨d,he,eq⟩ := hk
  obtain ⟨c,rfl⟩ := (H.source ha).product_orbit hc Y.P ht e k d (M k)
    (hd d he (by rwa [eq])) (by rw [Y.I.pair_eq,eq])
  have ep : Y.I.product (A.D.orbital c) k = Y.I.product e k :=
    Finsupp.single_left_injective (one_ne_zero : (1 : ℂ) ≠ 0)
      ((Y.I.pair_eq _ _).symm.trans (by rw [Y.P.pair_orbital,eq]))
  have ec := (Prod.mk.inj (Y.I.product_injective
    (a₁ := (A.D.orbital c,k)) (a₂ := (e,k)) ep)).1
  apply hn
  rw [← eq]
  exact (hp Y).2.1 c k ⟨_,he,rfl⟩ (by rwa [ec])

include H ha hc hp M hd in
theorem identityBasis (hy : Y.atLevel ∈ X.cases) (B : ∀ k, Y.TransferBlock k)
    (htp : ∀ δ l, Y.TensorPart δ.1 (Y.I.productE δ l).1)
    (hgt : A.G.toMultipleGroup.IsQuasiSplit → A.Z.HeightMaps (S \ A.V))
    (hn : A.G.toMultipleGroup.IsQuasiSplit →
      ∀ δ (k : ↥(A.Z.semisimpleFactors (S \ A.V))), k.val ∉ A.Z.unramifiedClasses A.V S →
        PlaceProjection.Regular.Normalization Y δ k) : X.IdentityBasis Y := by
  have hi := (H.source ha).independent hc (fun v => (Finset.mem_sdiff.mp v.property).2)
    Y.P.stabilizer ht Y.P.orbital M
  have ho := Enlargement.ordinaryProducts_of_tensorParts hi htp
  refine ⟨hy,H.identity_of_measures ha hc hp ht M hd,
    fun hr p _ => ho.productLaws hi (fun k => (B k).mem_span hi) hr p,?_⟩
  intro R h hr hq
  exact (Y.regularProductsOfMeasures hc (hgt hq)
    fun δ k hk => (hn hq δ k hk).measures hc).stableTensor
      (R.normalization h hq) (R.normalization hy hq) ho hi hr

end RawFamilies

namespace LeviData

variable (L : X.LeviData A) {Y : L.L.Level S} (full : X.IdentityBasis Y.full)
    (sub : ∀ i, X.IdentityBasis (Y.sub i)) (s : ∀ i, (Y.sub i).I.Stable → ℂ)
    (hi : UnipotentInductionStatement.{u,v,w,r}) {p : A.ζ.Part A.V}
    (hp : A.ζ.IsUnipotentPart A.V p)

omit [DecidableEq (Place F)] in
include hi in
theorem induction_unipotent (i : L.L.Index) (e : (L.L.levi i).M.D.Γ)
    (a : A.ζ.Part A.V) (he : (L.L.levi i).indΓ e a ≠ 0) :
    e ∈ (L.L.levi i).M.D.Γunip ↔ A.ζ.IsUnipotentPart A.V a :=
  ((L.L.levi i).M.D.mem_Γunip_iff_part e).trans
    ((hi (A := A)).2.1 _ _ _ (L.support i e a he))

omit [DecidableEq (Place F)] in
include hi hp in
theorem supported_identity (i : L.L.Index) : (L.L.levi i).SupportedAt p := by
  intro e he a ha
  by_contra hn
  exact ha (((L.induction_unipotent hi i e a hn).mp he).unique hp)

/-- Select identity parts on the enlarged cases by uniqueness and
obtain their support properties directly from the orbital products. -/
def identityParts : Y.IdentityParts p where
  full := (hi (A := Y.full.atLevel)).1.exists.choose
  sub i := (hi (A := (Y.sub i).atLevel)).1.exists.choose
  full_unip := (hi (A := Y.full.atLevel)).1.exists.choose_spec
  sub_unip i := (hi (A := (Y.sub i).atLevel)).1.exists.choose_spec
  full_products := full.identity
  sub_products i := (sub i).identity
  induction i e he := (L.induction_unipotent hi i e p he).mpr hp

def identityLevel : StableLevel A p S :=
  ⟨L.L,L.W,Y,L.identityParts full sub hi hp,s⟩

theorem identityInputs (R : X.HeckeRealization) (ha : A ∈ X.cases)
    (hr : TransferRowsStatement.{u}) (q : FinitePlace F) (hq : Sum.inr q ∈ S)
    (ho : Nonempty (L.identityLevel full sub s hi hp).TestData) :
    (L.identityLevel full sub s hi hp).IdentityInputs := by
  let Q := L.identityParts full sub hi hp
  refine ⟨hp,X.elliptic full.member,fun i => X.elliptic (sub i).member,
    ⟨full.laws hr Q.full Q.full_unip,fun i => (sub i).laws hr _ (Q.sub_unip i)⟩,ho,?_,
    ⟨R.hasTrace full.member q hq,fun i => R.hasTrace (sub i).member q hq⟩⟩
  intro h
  exact ⟨full.tensor R ha hr h,fun i =>
    ⟨(sub i).tensor R (L.member i) hr (L.quasiSplit h i), L.stable h i,
      L.supported_identity hi hp i⟩⟩

end LeviData
end CoefficientSystem.Resolved
end Langlands.Stabilization.Geometric
