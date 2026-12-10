import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalFrameLattice
import Langlands.Shimura.PEL.HarrisKottwitzIntegralNormalAction
import Langlands.Shimura.PEL.HarrisKottwitzTameLatticePower
import Langlands.AbelianScheme.Tate.AwayLatticeRealization
import Langlands.AlgebraicGeometry.ProjectiveSpace.FiniteAffineNeighborhoods

/-! # A tame-level invariant lattice for the integral Harris functor -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index exists_primeTo_lattice_bounds primeToIntegralFiniteAdeleModule)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open HarrisKottwitzPrimeLocalTuple (TameGroup TameLevel)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "R₀" => Global.primeToIntegralFiniteAdeles p
local notation "V" => R ⊗[ℚ] A
local notation "G" => TameGroup D p
local notation "reg" => HarrisKottwitzPrimeLocalTuple.tameRegular (D := D) (p := p)

namespace HarrisKottwitzPrimeLocalDatum

variable (Dat) (W : TameLevel D p)

local instance : Module R₀ V := referenceAwayScalarModule

/-- Intersect all translates of the reference lattice by the tame group at level `W`. -/
def tameInvariantLattice : Submodule R₀ V :=
  ⨅ g : W.subgroup, Dat.awayReferenceLattice.comap
    (show V →ₗ[R₀] V from
      { ((reg) (g : G)).toAddEquiv.toAddMonoidHom with
        map_smul' := fun r x => ((reg) (g : G)).map_smul (r : R) x })

theorem mem_tameInvariantLattice {v : V} :
    v ∈ Dat.tameInvariantLattice W ↔
      ∀ g : W.subgroup, (reg) (g : G) v ∈ Dat.awayReferenceLattice := by
  unfold tameInvariantLattice
  rw [Submodule.mem_iInf]
  rfl

/-- Every element of the coarse level preserves the intersection lattice. -/
theorem tameInvariantLattice_mul_iff (g : W.subgroup) (x : V) :
    (reg) (g : G) x ∈ Dat.tameInvariantLattice W ↔ x ∈ Dat.tameInvariantLattice W := by
  simp only [mem_tameInvariantLattice]
  constructor
  · intro hx h
    have hh := hx (h * g⁻¹)
    rw [← LinearEquiv.mul_apply, ← map_mul] at hh
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_mul_cancel_right] using hh
  · intro hx h
    have hh := hx (h * g)
    simpa only [Subgroup.coe_mul, map_mul, LinearEquiv.mul_apply] using hh

#print axioms mem_tameInvariantLattice
#print axioms tameInvariantLattice_mul_iff

end HarrisKottwitzPrimeLocalDatum

namespace HarrisKottwitzPrimeLocalTuple

variable {P : Prerequisites.{0}} {S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a : HarrisGeometricPoint S} (η : X.AwayFrame hAway compatibility a)
    (W : TameLevel D p)

/-- The coarse-level lattice transported to the rational Tate module at the frame. -/
def AwayFrame.tameInvariantImage : AddSubgroup (X.AwayTate a) := by
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  exact (Dat.tameInvariantLattice W).toAddSubgroup.map η.toAwayLinearEquiv.toAddEquiv.toAddMonoidHom

theorem AwayFrame.apply_mem_tameInvariantImage_iff (v : V) :
    η.1 v ∈ η.tameInvariantImage W ↔ v ∈ Dat.tameInvariantLattice W := by
  change (∃ x ∈ Dat.tameInvariantLattice W, η.1 x = η.1 v) ↔ _
  exact ⟨fun ⟨x, hx, h⟩ => η.1.injective h ▸ hx, fun h => ⟨v, h, rfl⟩⟩

/-- The intersection lattice of the chosen frame is compatible with path transport
of a coarse level orbit. -/
theorem AwayFrame.tameInvariantImage_transport {b : HarrisGeometricPoint S}
    (ξ : X.AwayFrame hAway compatibility b)
    (level : X.AwayLevel hAway compatibility W)
    (hη : level.orbit a = TameOrbit.mk W (fun x => η.1 x))
    (hξ : level.orbit b = TameOrbit.mk W (fun x => ξ.1 x))
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor b.hom b.finiteFibers)
    (w : X.AwayTate a) :
    X.awayPath γ w ∈ ξ.tameInvariantImage W ↔ w ∈ η.tameInvariantImage W := by
  let := precomposition (D := D) (p := p) (X.AwayTate b)
  have ht := level.transport γ
  rw [hη, hξ, TameOrbit.postcomp_mk] at ht
  obtain ⟨u, hu, he⟩ := (RightOrbit.mk_eq_mk W.subgroup
    (fun x => ξ.1 x) (X.awayPath γ ∘ fun x => η.1 x)).mp ht.symm
  obtain ⟨x, rfl⟩ := η.1.surjective w
  have hx : X.awayPath γ (η.1 x) = ξ.1 ((reg) u x) := congrFun he x
  rw [hx, ξ.apply_mem_tameInvariantImage_iff, η.apply_mem_tameInvariantImage_iff]
  exact Dat.tameInvariantLattice_mul_iff W ⟨u, hu⟩ x

local notation "ι" => Langlands.GroupScheme.Tate.toRational X.abelian.toGrp (Over.mk a.hom)
  (fun m => Nat.Coprime m p)

private theorem exists_translated_lattice_lower_bound (u : G) :
    ∃ k : Index (fun m => m.Coprime p), ∀ x : Tate.AwayAt X.abelian a.hom p,
      ∃ v : V, η.1 v = k.val • ι x ∧ (reg) u v ∈ Dat.awayReferenceLattice := by
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  let := primeToIntegralFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  let := HarrisKottwitzPrimeLocalDatum.referenceAwayScalarModule (A := A) (p := p)
  let e := ((reg) u).symm.trans η.toAwayLinearEquiv
  let e₀ : V ≃ₗ[R₀] X.AwayTate a :=
    { e.toAddEquiv with map_smul' := fun r x => e.map_smul (r : R) x }
  obtain ⟨k, hlo, _⟩ := exists_primeTo_lattice_bounds hAway X.abelian
    (Module.finrank ℚ E * n ^ 2) X.dimension a.hom
    (fun m hm hp => awayIndex_isUnit s ⟨m, hm, hp⟩)
    (Dat.referenceAwayBasis.map e)
  refine ⟨k, fun x => ?_⟩
  have hl : Submodule.span R₀ (Set.range (Dat.referenceAwayBasis.map e)) =
      Dat.awayReferenceLattice.map e₀.toLinearMap := by
    rw [Dat.awayReferenceLattice_eq_span_basis, Submodule.map_span, ← Set.range_comp]
    rfl
  have hx := hlo x
  dsimp only at hx
  rw [hl] at hx
  obtain ⟨v, hv, he⟩ := hx
  refine ⟨((reg) u).symm v, he, ?_⟩
  rw [LinearEquiv.apply_symm_apply]
  exact hv

/-- A fine normal subgroup that preserves the reference lattice makes the
intersection a finite intersection of translates. One prime-to-`p` multiplier then
bounds the intersection and the actual integral Tate image in both directions. -/
theorem AwayFrame.exists_tameInvariantImage_bounds {U : TameLevel D p}
    [(U.subgroup.subgroupOf W.subgroup).Normal]
    (hU : ∀ u ∈ U.subgroup, ∀ v : V,
      (reg) u v ∈ Dat.awayReferenceLattice ↔ v ∈ Dat.awayReferenceLattice) :
    ∃ k : Index (fun m => m.Coprime p),
      (∀ x : Tate.AwayAt X.abelian a.hom p, k.val • ι x ∈ η.tameInvariantImage W) ∧
      (∀ w ∈ η.tameInvariantImage W, ∃ x : Tate.AwayAt X.abelian a.hom p,
        ι x = k.val • w) := by
  classical
  let J := TameResidualGroup U W
  let : Fintype J := Fintype.ofFinite J
  choose σ hσ using (QuotientGroup.mk_surjective (s := U.subgroup.subgroupOf W.subgroup))
  choose k hk using (fun q : J => exists_translated_lattice_lower_bound η (σ q : W.subgroup))
  obtain ⟨k₀, _, hu⟩ := η.exists_lattice_bounds
  let N := ∏ q : J, (k q).val
  have hN : 0 < N := Finset.prod_pos fun q _ => (k q).property.1
  have hpN : N.Coprime p := Nat.coprime_prod_left_iff.mpr (fun q _ => (k q).property.2)
  refine ⟨⟨k₀.val * N, Nat.mul_pos k₀.property.1 hN, k₀.property.2.mul_left hpN⟩, ?_, ?_⟩
  · intro x
    obtain ⟨v, hv⟩ := η.1.surjective ((k₀.val * N) • ι x)
    rw [← hv, η.apply_mem_tameInvariantImage_iff, Dat.mem_tameInvariantLattice]
    intro u
    let q : J := QuotientGroup.mk u
    have hq : u / σ q ∈ U.subgroup.subgroupOf W.subgroup :=
      QuotientGroup.eq_iff_div_mem.mp (hσ q).symm
    have hmem : (reg) (u : G) v ∈ Dat.awayReferenceLattice ↔
        (reg) (σ q : G) v ∈ Dat.awayReferenceLattice := by
      have he : u = (u / σ q) * σ q := by simp
      have hh := hU ((u / σ q : W.subgroup) : G) hq ((reg) (σ q : G) v)
      rw [← LinearEquiv.mul_apply, ← map_mul, ← Subgroup.coe_mul, ← he] at hh
      exact hh
    apply hmem.mpr
    obtain ⟨m, hm⟩ : (k q).val ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ q)
    obtain ⟨v₀, hv₀, hmem₀⟩ := hk q x
    have he : v = (k₀.val * m) • v₀ := by
      apply η.1.injective
      rw [hv, map_nsmul, hv₀, smul_smul, hm]
      congr 1
      ac_rfl
    rw [he, map_nsmul]
    exact Dat.awayReferenceLattice.toAddSubgroup.nsmul_mem hmem₀ _
  · intro w hw
    obtain ⟨v, rfl⟩ := η.1.surjective w
    have hv := (Dat.mem_tameInvariantLattice W).mp ((η.apply_mem_tameInvariantImage_iff W v).mp hw) 1
    change v * 1 ∈ Dat.awayReferenceLattice at hv
    rw [mul_one] at hv
    obtain ⟨x, hx⟩ := hu (η.1 v) ((η.apply_mem_lattice_iff v).mpr hv)
    exact ⟨N • x, by rw [map_nsmul, hx, smul_smul, mul_comm]⟩

variable {W}
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W)

/-- An actual abelian scheme in the prime-local isogeny class, realizing the coarse
invariant lattice at every frame representing the level. -/
structure TameInvariantModel where
  abelian : AbelianScheme S
  iso : (CoefficientExtension.of abelian : PrimeToPCategory p S) ≅
    CoefficientExtension.of x.tuple.abelian
  mem_iff (b : HarrisGeometricPoint S) (ξ : x.tuple.AwayFrame hAway compatibility b)
      (_hξ : x.level.orbit b = TameOrbit.mk W (fun v => ξ.1 v)) (w : x.tuple.AwayTate b) :
    w ∈ ξ.tameInvariantImage W ↔ ∃ z : Tate.AwayAt abelian b.hom p,
      Tate.rationalHomMap (Over.mk b.hom) (fun m => m.Coprime p)
        (homPToHom0 p _ _ iso.hom)
        (GroupScheme.Tate.toRational abelian.toGrp (Over.mk b.hom) (fun m => m.Coprime p) z) = w

/-- Finite étale torsion realizes the invariant lattice on a connected base.
Rational Tate transport identifies its images at the other geometric points. -/
theorem nonempty_tameInvariantModel [ConnectedSpace S] {U : TameLevel D p}
    [(U.subgroup.subgroupOf W.subgroup).Normal]
    (hU : ∀ u ∈ U.subgroup, ∀ v : V,
      (reg) u v ∈ Dat.awayReferenceLattice ↔ v ∈ Dat.awayReferenceLattice) :
    Nonempty (TameInvariantModel x) := by
  let a : HarrisGeometricPoint S := Classical.arbitrary _
  obtain ⟨η, hη⟩ := x.level.represented a
  obtain ⟨k, hlo, hup⟩ := η.exists_tameInvariantImage_bounds W hU
  have hfib := Langlands.AlgebraicGeometry.hasFiberwiseAffineNeighborhoods_of_locally_hProjective
    x.tuple.abelian.X.hom x.tuple.projective
  obtain ⟨B, e, he⟩ := Tate.exists_primeToPLattice_realization a.hom a.finiteFibers
    torsionFiniteEtale x.tuple.abelian (awayIndex_isUnit s) hfib (η.tameInvariantImage W)
    (fun g w => η.tameInvariantImage_transport W η x.level hη hη g.asIso w) k hlo hup
  refine ⟨⟨B, e, ?_⟩⟩
  intro b ξ hξ w
  obtain ⟨γ⟩ := geometricPathExists a.hom b.hom a.finiteFibers b.finiteFibers
  let ψ := x.tuple.awayPath γ
  let ψB := Tate.integralTransport torsionFiniteEtale B (fun m => m.Coprime p) (awayIndex_isUnit s) γ
  obtain ⟨v, rfl⟩ := ψ.surjective w
  change ψ v ∈ ξ.tameInvariantImage W ↔ _
  rw [η.tameInvariantImage_transport W ξ x.level hη hξ γ v, he]
  let f := homPToHom0 p B x.tuple.abelian e.hom
  have hcomp (z : Tate.AwayAt B a.hom p) :
      Tate.rationalHomMap (Over.mk b.hom) (fun m => m.Coprime p) f
        (GroupScheme.Tate.toRational B.toGrp (Over.mk b.hom) (fun m => m.Coprime p) (ψB z)) =
      ψ (Tate.rationalHomMap (Over.mk a.hom) (fun m => m.Coprime p) f
        (GroupScheme.Tate.toRational B.toGrp (Over.mk a.hom) (fun m => m.Coprime p) z)) := by
    dsimp only [ψB, ψ, awayPath]
    rw [Tate.toRational_transport]
    exact (Tate.rationalTransport_homMap torsionFiniteEtale (fun m => m.Coprime p)
      (awayIndex_isUnit s) f γ _).symm
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨ψB z, (hcomp z).trans (congrArg ψ hz)⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := ψB.surjective z
    exact ⟨y, ψ.injective ((hcomp y).symm.trans hz)⟩

#print axioms AwayFrame.apply_mem_tameInvariantImage_iff
#print axioms AwayFrame.tameInvariantImage_transport
#print axioms exists_translated_lattice_lower_bound
#print axioms AwayFrame.exists_tameInvariantImage_bounds
#print axioms nonempty_tameInvariantModel

end HarrisKottwitzPrimeLocalTuple

end Langlands.Shimura.CentralSimpleUnitaryData
