import Langlands.Endoscopy.Weighted.DiagramParabolicMatching
import Langlands.Endoscopy.Weighted.DiagramForwardShiftRestrictionProof
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.CorepresentedComultiplication
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # The rational direction on the unramified torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison LocalDuality CentralProjection
open DiagramForwardShiftRestrictionProof

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [Field F]

namespace DiagramRationalDirection

section Transport

variable {K : Type} [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

local notation "k" => algebraBaseMap F K
local notation "B" => GroupScheme.baseChange (algebraBaseMap F K)

theorem transport (σ : K ≃ₐ[F] K) (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ (B).obj G)
    (f : (B).obj G ⟶ (B).obj H) :
    let a := galoisBaseMap F K σ
    let h := galoisBaseMap_over F K σ
    transportCocharacter k a h H (χ ≫ f) =
      transportCocharacter k a h G χ ≫ Descent.pullHom a h h f := by
  intro a h
  unfold transportCocharacter Descent.pullHom
  change _ = (_ ≫ _ ≫ (descentBaseChangeIso k a h G).hom) ≫
    (descentBaseChangeIso k a h G).inv ≫ _ ≫ _
  rw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  rfl

private theorem zero_pairing {T : CommGroupScheme (Spec (CommRingCat.of K))}
    {M : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (i : T.toGrp ⟶ M) (x : cocharacterLattice T)
    (hc : IsCentral (CommGroupScheme.groupHom x ≫ i)) {χ : characterLattice T}
    (hχ : χ ∈ relativeRoots i) : latticePairing T χ x = 0 := by
  have hz := root_restrict_eq_zero_of_isCentral i x isSplitTorus_gm hc hχ
  rw [latticePairing_apply, hz]
  exact AddEquiv.map_zero _

theorem central_lattice (m : DiagramPinned F K) (ν : m.datum.Y)
    (hc : IsCentral (CommGroupScheme.groupHom ν ≫ m.pin.toSplitPinning.inclusion)) :
    ν ∈ centralLattice m.datum := by
  apply DiagramCentersProof.mem_centralLattice.mpr
  intro j
  change m.pin.toSplitPinning.rootDatum.toLinearMap (m.pin.toSplitPinning.rootDatum.root j) ν = 0
  rw [m.pin.toSplitPinning.isRootDatum.1]
  apply zero_pairing _ _ hc
  rw [relativeRoots_eq_roots, ← m.pin.toSplitPinning.isRootDatum.2.1]
  exact ⟨j, rfl⟩

/-- A central cocharacter rational on the other side of an inner comparison
is fixed by the pinned action, even if the chosen torus chart is geometric. -/
theorem of_inner (m : DiagramPinned F K) (ν : m.datum.Y)
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (x : cocharacterLattice T) (i : T.toGrp ⟶ H)
    (ψ : (B).obj m.group ≅ (B).obj H) (hψ : DiagramInnerComparison ψ)
    (hc : IsCentral (CommGroupScheme.groupHom x ≫ i))
    (he : (CommGroupScheme.groupHom ν ≫ m.pin.toSplitPinning.inclusion) ≫ ψ.hom =
      CommGroupScheme.groupHom (cocharacterLattice.baseChange k T x) ≫ (B).map i) :
    ν ∈ centralLattice m.datum ∧
      ∀ σ : K ≃ₐ[F] K, (pinningStar m.pin σ).val.coweightEquiv.symm ν = ν := by
  let c := CommGroupScheme.groupHom ν ≫ m.pin.toSplitPinning.inclusion
  have hc' : IsCentral c := by
    have h : IsCentral (c ≫ ψ.hom) := by
      unfold c
      rw [he, cocharacterLattice.groupHom_baseChange_dynamic, ← Dynamic.baseChangeCocharacter_comp]
      exact (hc.baseChange k).comp _
    simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      using h.comp_iso ψ.symm
  have hz := central_lattice m ν hc'
  refine ⟨hz, fun σ => ?_⟩
  have hfix (τ : K ≃ₐ[F] K) : cocharacterLattice.galoisRepresentation F K m.pin.torus τ ν = ν := by
    apply detect m
    rw [transport_inclusion]
    obtain ⟨u, hu⟩ := hψ τ
    let a := galoisBaseMap F K τ
    have ha := galoisBaseMap_over F K τ
    have eq := transport τ c ψ.hom
    have hhom := congrArg Iso.hom hu
    rw [Descent.pullIso_hom, Iso.trans_hom] at hhom
    have he' : c ≫ ψ.hom =
        CommGroupScheme.groupHom (cocharacterLattice.baseChange k T x) ≫ (B).map i := he
    have hx : transportCocharacter k a ha T.toGrp
        (CommGroupScheme.groupHom (cocharacterLattice.baseChange k T x)) =
        CommGroupScheme.groupHom (cocharacterLattice.baseChange k T x) :=
      congrArg CommGroupScheme.groupHom
        (cocharacterLattice.galoisRepresentation_baseChange F K T τ x)
    dsimp only at eq
    rw [he', transportCocharacter_naturality, hx, ← he', hhom, ← Category.assoc] at eq
    have e := (cancel_mono ψ.hom).mp eq
    apply (cancel_mono (((B).obj m.group).innerIso u).hom).mp
    exact e.symm.trans (hc'.comp_innerIso_hom u).symm
  have hg : (m.pin.galoisAction σ).coweightEquiv.symm ν = ν := by
    rw [LinearEquiv.symm_apply_eq]
    exact (hfix σ⁻¹).symm
  obtain ⟨w, hw⟩ := m.pin.exists_weyl_mul_galoisAction_eq_starAction σ
  change (m.pin.starAction σ).val.coweightEquiv.symm ν = ν
  rw [← hw, DiagramActionsProof.cw_symm_mul, hg]
  exact DiagramActionsProof.weyl_central (Q := m.datum) w.property hz

end Transport
end DiagramRationalDirection

universe v

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {m a h b g w : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData m a h b g} {U : DiagramReferenceCoordinates D L.D m.datum}

local notation "Ω" => SeparableClosure F
local notation "β" => algebraBaseMap F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- An original rational direction in the fixed torus of the integral
diagram. Its quotient is central in the original endoscopic Levi. -/
structure DiagramRationalDirection (Q : DiagramUnramified O ε)
    (L : DiagramLieData m a h b g) (U : DiagramReferenceCoordinates D L.D m.datum) where
  x : cocharacterLattice Q.torus.W
  y : g.datum.Y
  original : U.fixed Q (cocharacterLattice.baseChange β Q.torus.W x) = L.C.g y
  dominant : ∀ i ∈ L.D.simple, 0 ≤ L.D.datum.root' i (L.C.g y)
  central : IsCentral (CommGroupScheme.groupHom x ≫ Q.torus.w ≫ Q.pair.π ≫ Q.pair.b ≫ Q.pair.k)
  ambient : DiagramAmbientComparisons Q L U y

namespace DiagramRationalDirection

variable (A : DiagramRationalDirection Q L U)

/-- The rational cocharacter on the quotient torus. -/
def quotient : cocharacterLattice Q.pair.B := A.x ≫ Additive.ofMul (Q.torus.w ≫ Q.pair.π)

theorem quotient_central : IsCentral (CommGroupScheme.groupHom A.quotient ≫ Q.pair.b) := by
  have hk : Mono Q.pair.k.hom.hom := by
    obtain ⟨-, R, c, j, hc, hj, he⟩ := Q.pair.neutral
    have : Mono j.hom.hom := Over.mono_of_mono_left _
    have : Mono c.hom.hom := hc.1
    rw [← he, Grp.comp_hom_hom]
    infer_instance
  apply IsCentral.of_comp hk
  change IsCentral (((CommGroupScheme.groupHom A.x ≫ Q.torus.w ≫ Q.pair.π) ≫ Q.pair.b) ≫ Q.pair.k)
  simp only [Category.assoc]
  exact A.central

variable (P : U.Comparison Q) (hp : U.projection = L.T.π)

include P hp in
theorem chart :
    L.T.π (L.C.g A.y) ≫ A.ambient.charts.first.hom =
      cocharacterLattice.baseChange β Q.pair.B A.quotient := by
  apply P.bijective.1
  rw [A.ambient.charts.first_eq, ← hp, ← A.original, P.square, quotient,
    cocharacterLattice.baseChange_comp]
  rfl

include P hp in
theorem projected :
    L.T.π (L.C.g A.y) ∈ centralLattice m.datum ∧
      ∀ σ : Ω ≃ₐ[F] Ω, (pinningStar m.pin σ).val.coweightEquiv.symm (L.T.π (L.C.g A.y)) =
        L.T.π (L.C.g A.y) := by
  apply of_inner m _ A.quotient Q.pair.b A.ambient.left A.ambient.innerLeft A.quotient_central
  rw [Category.assoc, A.ambient.source, ← A.chart P hp]
  unfold DiagramUnramifiedCharts.source
  rw [← Category.assoc]
  rfl

/-- The parabolic comparison with the fixedness and centrality fields
deduced from the original rational cocharacter. -/
def parabolic (P : U.Comparison Q) (hp : U.projection = L.T.π) (q : DiagramParabolicLift L w) :
    DiagramParabolicMatching Q L U w where
  lift := q
  y := A.y
  dominant := A.dominant
  central := (A.projected P hp).1
  rational := (A.projected P hp).2
  ambient := A.ambient

end DiagramRationalDirection
end Langlands.Endoscopy.Weighted
