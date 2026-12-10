import Langlands.AbelianScheme.Tate.AwayLatticeReflection
import Langlands.Shimura.PEL.HarrisKottwitzTameInvariantLattice

/-! # Base change and comparison for tame-invariant integral models -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (toRational)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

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
    {P : Prerequisites.{0}} {S T : Scheme.{0}} [IsLocallyNoetherian S] [IsLocallyNoetherian T]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {t : T ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {W : TameLevel D p}
    {x y : WithAwayLevel (Dat := Dat) (P := P) (s := s) hAway compatibility W}

local notation "orders" => (fun m => Nat.Coprime m p)
local notation "rat" => (CoefficientExtension.toRationalization
  (C := AbelianScheme S) (PrimeLocalIntegers.toRat p))
local notation "reg" => tameRegular (D := D) (p := p)

/-- Leveled isomorphisms preserve the transported coarse invariant lattices. -/
theorem WithAwayLevel.Iso.mem_tameInvariantImage_iff (e : WithAwayLevel.Iso x y)
    {a : HarrisGeometricPoint S}
    (η : x.tuple.AwayFrame hAway compatibility a)
    (ξ : y.tuple.AwayFrame hAway compatibility a)
    (hη : x.level.orbit a = TameOrbit.mk W (fun v => η.1 v))
    (hξ : y.level.orbit a = TameOrbit.mk W (fun v => ξ.1 v))
    (w : x.tuple.AwayTate a) :
    e.tupleIso.awayMap a w ∈ ξ.tameInvariantImage W ↔ w ∈ η.tameInvariantImage W := by
  let := precomposition (D := D) (p := p) (y.tuple.AwayTate a)
  have ht := e.orbit_eq a
  rw [hη, hξ, TameOrbit.postcomp_mk] at ht
  obtain ⟨u, hu, he⟩ := (RightOrbit.mk_eq_mk W.subgroup
    (fun v => ξ.1 v) (e.tupleIso.awayMap a ∘ fun v => η.1 v)).mp ht.symm
  obtain ⟨v, rfl⟩ := η.1.surjective w
  have hv : e.tupleIso.awayMap a (η.1 v) = ξ.1 ((reg) u v) := congrFun he v
  rw [hv, ξ.apply_mem_tameInvariantImage_iff, η.apply_mem_tameInvariantImage_iff]
  exact Dat.tameInvariantLattice_mul_iff W ⟨u, hu⟩ v

namespace TameInvariantModel

variable (M : TameInvariantModel x) (N : TameInvariantModel y)

private theorem compare_preserves_image (e : WithAwayLevel.Iso x y)
    (a : HarrisGeometricPoint S) (z : Tate.AwayAt M.abelian a.hom p) :
    ∃ z' : Tate.AwayAt N.abelian a.hom p,
      Tate.rationalHomMap (Over.mk a.hom) orders
        (homPToHom0 p _ _ ((M.iso ≪≫ e.tupleIso.iso) ≪≫ N.iso.symm).hom)
        (toRational M.abelian.toGrp (Over.mk a.hom) orders z) =
      toRational N.abelian.toGrp (Over.mk a.hom) orders z' := by
  let T := Over.mk a.hom
  obtain ⟨η, hη⟩ := x.level.represented a
  obtain ⟨ξ, hξ⟩ := y.level.represented a
  let w := Tate.rationalIso T orders (Functor.mapIso rat M.iso)
    (toRational M.abelian.toGrp T orders z)
  have hw : w ∈ η.tameInvariantImage W := (M.mem_iff a η hη w).mpr ⟨z, rfl⟩
  have hw' := (e.mem_tameInvariantImage_iff η ξ hη hξ w).mpr hw
  obtain ⟨z', hz'⟩ := (N.mem_iff a ξ hξ _).mp hw'
  refine ⟨z', ?_⟩
  apply (Tate.rationalIso T orders (Functor.mapIso rat N.iso)).injective
  change Tate.rationalIso T orders (Functor.mapIso rat N.iso)
    (Tate.rationalIso T orders
      (Functor.mapIso rat ((M.iso ≪≫ e.tupleIso.iso) ≪≫ N.iso.symm))
      (toRational M.abelian.toGrp T orders z)) = _
  change Tate.rationalIso T orders (Functor.mapIso rat N.iso)
    (toRational N.abelian.toGrp T orders z') = e.tupleIso.awayMap a w at hz'
  rw [hz', ← LinearEquiv.trans_apply, ← Tate.rationalIso_trans, ← Functor.mapIso_trans]
  rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl, Functor.mapIso_trans, Tate.rationalIso_trans]
  rfl

/-- An isomorphism of leveled tuples induces an actual isomorphism between their
invariant integral models. -/
theorem exists_actual_compare [ConnectedSpace S] (e : WithAwayLevel.Iso x y) :
    ∃ i : M.abelian ≅ N.abelian,
      homToHomP p i.hom = ((M.iso ≪≫ e.tupleIso.iso) ≪≫ N.iso.symm).hom ∧
      homToHomP p i.inv = ((M.iso ≪≫ e.tupleIso.iso) ≪≫ N.iso.symm).inv := by
  let a : HarrisGeometricPoint S := Classical.arbitrary _
  apply Tate.exists_iso_of_away_images torsionFiniteEtale (awayIndex_isUnit s) a.hom
  · exact M.compare_preserves_image N e a
  · intro z
    obtain ⟨z', hz'⟩ := N.compare_preserves_image M e.symm a z
    have hInv : ((N.iso ≪≫ e.symm.tupleIso.iso) ≪≫ M.iso.symm).hom =
        ((M.iso ≪≫ e.tupleIso.iso) ≪≫ N.iso.symm).inv := by
      change compP p _ _ _ (compP p _ _ _ N.iso.hom e.tupleIso.iso.inv) M.iso.inv =
        compP p _ _ _ N.iso.hom (compP p _ _ _ e.tupleIso.iso.inv M.iso.inv)
      exact compP_assoc (p := p) N.iso.hom e.tupleIso.iso.inv M.iso.inv
    rw [hInv] at hz'
    exact ⟨z', hz'⟩

variable (b : T ⟶ S) (hb : b ≫ s = t)

private theorem pullback_frame_lattice (a : HarrisGeometricPoint T)
    (η : x.tuple.AwayFrame hAway compatibility (a.comp b)) (w : (x.tuple.pullbackOver b hb).AwayTate a) :
    w ∈ (η.pullbackOver (hb := hb)).tameInvariantImage W ↔
      x.tuple.awayTateComparison b hb a w ∈ η.tameInvariantImage W := by
  obtain ⟨v, rfl⟩ := (η.pullbackOver (hb := hb)).1.surjective w
  rw [AwayFrame.apply_mem_tameInvariantImage_iff]
  have hv : x.tuple.awayTateComparison b hb a ((η.pullbackOver (hb := hb)).1 v) = η.1 v :=
    (x.tuple.awayTateComparison b hb a).apply_symm_apply _
  rw [hv, AwayFrame.apply_mem_tameInvariantImage_iff]

/-- An invariant integral model pulls back to the invariant integral model of
the pulled-back leveled tuple. -/
def pullbackOver : TameInvariantModel (x.pullbackOver b hb) where
  abelian := (baseChange b).obj M.abelian
  iso := (primeToPBaseChange p b).mapIso M.iso
  mem_iff a ξ hξ w := by
    obtain ⟨η, hη⟩ := x.level.represented (a.comp b)
    let η' := η.pullbackOver (hb := hb)
    have hη' : (x.pullbackOver b hb).level.orbit a = TameOrbit.mk W (fun v => η'.1 v) := by
      change TameOrbit.postcomp (x.tuple.awayTateComparison b hb a).symm
        (x.level.orbit (a.comp b)) = _
      rw [hη, TameOrbit.postcomp_mk]
      rfl
    have he := (WithAwayLevel.Iso.refl (x.pullbackOver b hb)).mem_tameInvariantImage_iff
      η' ξ hη' hξ w
    dsimp only [WithAwayLevel.Iso.refl] at he
    rw [PrimeToPIso.awayMap_refl] at he
    change (w ∈ ξ.tameInvariantImage W ↔ w ∈ η'.tameInvariantImage W) at he
    rw [he, pullback_frame_lattice b hb a η w, M.mem_iff (a.comp b) η hη]
    let β := x.tuple.awayTateComparison b hb a
    let i := Tate.integralBaseChange b M.abelian (Over.mk a.hom) orders
    let M' := (baseChange b).obj M.abelian
    let X' := (baseChange b).obj x.tuple.abelian
    let f := homPToHom0 p M.abelian x.tuple.abelian M.iso.hom
    let image₀ (z : Tate.AwayAt M.abelian (a.comp b).hom p) :=
      Tate.rationalHomMap (Over.mk (a.comp b).hom) orders f
        (toRational M.abelian.toGrp (Over.mk (a.comp b).hom) orders z)
    let image₁ (z : Tate.AwayAt M' a.hom p) :=
      Tate.rationalHomMap (Over.mk a.hom) orders
        (homPToHom0 p M' X' (baseChangeHomP p b M.iso.hom))
        (toRational M'.toGrp (Over.mk a.hom) orders z)
    change (∃ z, image₀ z = β w) ↔ ∃ z, image₁ z = w
    have hc (z : Tate.AwayAt M' a.hom p) : β (image₁ z) = image₀ (i z) := by
      have hh := Tate.rationalBaseChange_homMap b (Over.mk a.hom) orders
        f (toRational M'.toGrp (Over.mk a.hom) orders z)
      rw [← homPToHom0_baseChangeHomP] at hh
      exact hh
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨z', rfl⟩ := i.surjective z
      exact ⟨z', β.injective ((hc z').trans hz)⟩
    · rintro ⟨z, hz⟩
      exact ⟨i z, (hc z).symm.trans (congrArg β hz)⟩

#print axioms WithAwayLevel.Iso.mem_tameInvariantImage_iff
#print axioms compare_preserves_image
#print axioms exists_actual_compare
#print axioms pullback_frame_lattice
#print axioms pullbackOver

end TameInvariantModel

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
