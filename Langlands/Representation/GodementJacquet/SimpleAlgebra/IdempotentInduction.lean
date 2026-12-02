import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicGroup
import Langlands.Algebra.CentralSimpleCorner
import Langlands.Group.HaarModulus
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Representation.Induction.Definitions
import Langlands.Representation.Twist.Definitions
import Langlands.Representation.Jacquet.Localization
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual
import Mathlib.RepresentationTheory.Basic

/-! # Normalized parabolic induction along an idempotent of a simple algebra

Let `e` be an idempotent of an algebra `B` over a field `F`. The Library's
`parabolicUnits F he` (the group `P_e`) is the image in `Bˣ` of the units of the upper
triangular subalgebra `{x | (1 - e) x e = 0}`; for finite-dimensional `B` it is the group of
units `g` of `B` with `(1 - e) g e = 0`. `upperCornerUnits F he` is the upper-corner subgroup
`U_e = 1 + e B (1 - e)` of `P_e`. For central simple `B` and `e ≠ 0, 1`, `P_e` and `U_e` are
the groups of rational points of a maximal proper `F`-parabolic subgroup of `Bˣ` and of its
unipotent radical; for `B = M_n(F)` and `e = diag(1_k, 0)` they are the block upper triangular
matrices and the upper unipotent block subgroup.

The map `g ↦ (e g e, (1 - e) g (1 - e))` is a group homomorphism from `P_e` to the product of
the unit groups of the corners `e B e` and `(1 - e) B (1 - e)` (`parabolicCornerHom`); its
kernel is `U_e`, and it identifies `P_e / U_e` with the Levi subgroup
`(e B e)ˣ × ((1 - e) B (1 - e))ˣ`. These constructions need no topology.

The half-modulus and the induced representation are defined when `F` is a nonarchimedean local
field and `B` is finite-dimensional over `F` with its module topology. For representations `σ'`
of `(e B e)ˣ` and `σ''` of `((1 - e) B (1 - e))ˣ`, `idempotentInduced F he σ' σ''` is then the
normalized smooth induced representation `Ind(Bˣ, P_e, σ' ⊗ σ'')`: the right translation action
of `Bˣ` on the functions `f : Bˣ → V' ⊗ V''`, fixed under right translation by some open
subgroup, with `f(p g) = δ_P(p)^{1/2} (σ'(e p e) ⊗ σ''((1-e) p (1-e))) f(g)` for `p ∈ P_e`,
where `δ_P(p)` is the modulus of conjugation by `p` on `U_e`. The definition accepts arbitrary
`σ'` and `σ''`. If `B` is central simple, `e ≠ 0, 1`, and `σ'`, `σ''` are smooth (every vector
has an open stabilizer, condition (2.2) of Godement–Jacquet 1972, printed p. 8), it is the
induced representation of Godement–Jacquet 1972, §2, (2.8.1)–(2.8.2), printed pp. 11–12.

`IsAbsolutelyCuspidal F π`, for an arbitrary representation `π` of `Bˣ` and with no topology on
`B`, is the Jacquet-vanishing condition of Godement–Jacquet (2.13): for every idempotent
`e ≠ 0, 1` the span of the vectors `π(u) v - v`, `u ∈ U_e`, is the whole space. For central
simple `B` over a nonarchimedean local field and admissible irreducible `π`, this is `V(P) = V`
in Godement–Jacquet's notation for every maximal proper parabolic subgroup `P = P_e`, which is
their definition (2.13) of an absolutely cuspidal representation (printed p. 26). The predicate
itself imposes neither admissibility nor irreducibility. When `B` is a division algebra its only
idempotents are `0` and `1`, so the condition is vacuous (the trivial action of `Bˣ` on `ℂ²`
satisfies it); in Godement–Jacquet's sense every admissible irreducible representation is then
absolutely cuspidal (printed p. 27). -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open scoped TensorProduct

section Corners

variable (F : Type*) [Field F] {B : Type*} [Ring B] [Algebra F B] {e : B}

/-- The opposite corner of an element of the parabolic subgroup vanishes. -/
theorem lower_eq_zero_of_mem_parabolicUnits (he : IsIdempotentElem e) {g : Bˣ}
    (hg : g ∈ parabolicUnits F he) : (1 - e) * (g : B) * e = 0 := by
  obtain ⟨u, rfl⟩ := hg
  exact u.val.property

private theorem mul_eq_of_lower_eq_zero_right {b : B}
    (hb : (1 - e) * b * e = 0) : b * e = e * b * e := by
  have h : b * e - e * b * e = 0 := by
    rw [← hb]
    noncomm_ring
  exact sub_eq_zero.mp h

private theorem mul_eq_of_lower_eq_zero_left {a : B}
    (ha : (1 - e) * a * e = 0) : (1 - e) * a = (1 - e) * a * (1 - e) := by
  rw [mul_sub, mul_one, ha, sub_zero]

/-- The element `e x e` of the corner `e B e`. -/
def toCorner (he : IsIdempotentElem e) (x : B) : he.Corner := ⟨e * x * e, x, rfl⟩

@[simp]
theorem toCorner_val (he : IsIdempotentElem e) (x : B) : (toCorner he x).1 = e * x * e := rfl

/-- On the upper triangular subalgebra, `x ↦ e x e` is multiplicative. -/
def cornerPart (he : IsIdempotentElem e) : parabolicSubalgebra F he →* he.Corner where
  toFun x := toCorner he (x : B)
  map_one' := Subtype.ext (by
    change e * 1 * e = e
    rw [mul_one, he.eq])
  map_mul' x y := Subtype.ext (by
    change e * ((x : B) * (y : B)) * e = (e * (x : B) * e) * (e * (y : B) * e)
    have hy := mul_eq_of_lower_eq_zero_right y.property
    calc e * ((x : B) * (y : B)) * e = e * (x : B) * ((y : B) * e) := by noncomm_ring
      _ = e * (x : B) * (e * (y : B) * e) := by rw [hy]
      _ = e * (x : B) * (e * e) * (y : B) * e := by rw [he.eq]; noncomm_ring
      _ = (e * (x : B) * e) * (e * (y : B) * e) := by noncomm_ring)

/-- On the upper triangular subalgebra, `x ↦ (1 - e) x (1 - e)` is multiplicative. -/
def complementPart (he : IsIdempotentElem e) : parabolicSubalgebra F he →* he.one_sub.Corner where
  toFun x := toCorner he.one_sub (x : B)
  map_one' := Subtype.ext (by
    change (1 - e) * 1 * (1 - e) = 1 - e
    rw [mul_one, he.one_sub.eq])
  map_mul' x y := Subtype.ext (by
    change (1 - e) * ((x : B) * (y : B)) * (1 - e) =
      ((1 - e) * (x : B) * (1 - e)) * ((1 - e) * (y : B) * (1 - e))
    have hx := mul_eq_of_lower_eq_zero_left x.property
    calc (1 - e) * ((x : B) * (y : B)) * (1 - e) = ((1 - e) * (x : B)) * (y : B) * (1 - e) := by
          noncomm_ring
      _ = (1 - e) * (x : B) * (1 - e) * (y : B) * (1 - e) := by conv_lhs => rw [hx]
      _ = (1 - e) * (x : B) * ((1 - e) * (1 - e)) * (y : B) * (1 - e) := by
        rw [he.one_sub.eq]
      _ = ((1 - e) * (x : B) * (1 - e)) * ((1 - e) * (y : B) * (1 - e)) := by noncomm_ring)

/-- The units of the upper triangular subalgebra are the parabolic subgroup. -/
def parabolicUnitsEquiv (he : IsIdempotentElem e) :
    (parabolicSubalgebra F he)ˣ ≃* parabolicUnits F he :=
  MonoidHom.ofInjective (Units.map_injective (f := (parabolicSubalgebra F he).val.toMonoidHom)
    Subtype.val_injective)

/-- The Levi projection `p ↦ (e p e, (1 - e) p (1 - e))` of the parabolic subgroup `P_e` onto
the product of the unit groups of the two corners. -/
def parabolicCornerHom (he : IsIdempotentElem e) :
    parabolicUnits F he →* (he.Corner)ˣ × (he.one_sub.Corner)ˣ :=
  ((Units.map (cornerPart F he)).prod (Units.map (complementPart F he))).comp
    (parabolicUnitsEquiv F he).symm.toMonoidHom

theorem parabolicCornerHom_fst_val (he : IsIdempotentElem e) (p : parabolicUnits F he) :
    ((parabolicCornerHom F he p).1.val).1 = e * ((p : Bˣ) : B) * e := by
  have h : (((parabolicUnitsEquiv F he).symm p : (parabolicSubalgebra F he)ˣ) :
      parabolicSubalgebra F he) = ((p : Bˣ) : B) :=
    congrArg Units.val (MonoidHom.apply_ofInjective_symm (Units.map_injective
      (f := (parabolicSubalgebra F he).val.toMonoidHom) Subtype.val_injective) p)
  change e * (((parabolicUnitsEquiv F he).symm p : (parabolicSubalgebra F he)ˣ) :
    parabolicSubalgebra F he) * e = _
  rw [h]

theorem parabolicCornerHom_snd_val (he : IsIdempotentElem e) (p : parabolicUnits F he) :
    ((parabolicCornerHom F he p).2.val).1 =
      (1 - e) * ((p : Bˣ) : B) * (1 - e) := by
  have h : (((parabolicUnitsEquiv F he).symm p : (parabolicSubalgebra F he)ˣ) :
      parabolicSubalgebra F he) = ((p : Bˣ) : B) :=
    congrArg Units.val (MonoidHom.apply_ofInjective_symm (Units.map_injective
      (f := (parabolicSubalgebra F he).val.toMonoidHom) Subtype.val_injective) p)
  change (1 - e) * (((parabolicUnitsEquiv F he).symm p : (parabolicSubalgebra F he)ˣ) :
    parabolicSubalgebra F he) * (1 - e) = _
  rw [h]

/-- The group `P_e` normalizes its upper-corner subgroup `U_e`. -/
theorem parabolicUnits_le_normalizer (he : IsIdempotentElem e) :
    parabolicUnits F he ≤ Subgroup.normalizer (upperCornerUnits F he : Set Bˣ) := by
  intro g hg
  obtain ⟨m, z, rfl⟩ := exists_levi_mul_upperCornerUnit F he g hg
  refine Subgroup.mul_mem _ (leviUnits_le_normalizer_upperCornerUnits F he ⟨m, rfl⟩) ?_
  exact Subgroup.le_normalizer ⟨Multiplicative.ofAdd z, rfl⟩

end Corners

section Topology

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {B : Type*} [Ring B] [Algebra F B] [FiniteDimensional F B] [TopologicalSpace B]
  [IsModuleTopology F B]

include F in
/-- The unit group of a finite-dimensional algebra over a nonarchimedean local field, with its
module topology, is locally compact. -/
theorem locallyCompactSpace_units : LocallyCompactSpace Bˣ := by
  have : T2Space F := LocalFieldTopology.t2Space F
  have : LocallyCompactSpace B := Langlands.HarmonicAnalysis.locallyCompactSpace_of_finiteDimensional F B
  exact (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := B)).locallyCompactSpace

include F in
/-- The unit group of a finite-dimensional algebra with its module topology is a topological
group. -/
theorem isTopologicalGroup_units : IsTopologicalGroup Bˣ := by
  have := IsModuleTopology.isTopologicalRing F B
  infer_instance

/-- The upper-corner subgroup `1 + e B (1 - e)` is closed. -/
theorem isClosed_upperCornerUnits {e : B} (he : IsIdempotentElem e) :
    IsClosed (upperCornerUnits F he : Set Bˣ) := by
  have := IsModuleTopology.isTopologicalRing F B
  have : T2Space F := LocalFieldTopology.t2Space F
  have : T2Space B := Langlands.HarmonicAnalysis.t2Space_of_finiteDimensional F B
  have hEq : (upperCornerUnits F he : Set Bˣ) =
      {g : Bˣ | e * ((g : B) - 1) * (1 - e) = (g : B) - 1} := by
    ext g
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx⟩ := z.toAdd.property
      change e * ((1 + (z.toAdd : B)) - 1) * (1 - e) = (1 + (z.toAdd : B)) - 1
      rw [← hx, cornerProjection_apply, add_sub_cancel_left]
      rw [show e * (e * x * (1 - e)) * (1 - e) = (e * e) * x * ((1 - e) * (1 - e)) by
        noncomm_ring, he.eq, he.one_sub.eq]
    · intro hg
      let z : offDiagonalCorner F e := ⟨(g : B) - 1, ⟨(g : B) - 1, hg⟩⟩
      refine ⟨Multiplicative.ofAdd z, Units.ext ?_⟩
      change 1 + ((g : B) - 1) = (g : B)
      abel
  rw [hEq]
  exact isClosed_eq
    ((continuous_const.mul (Units.continuous_val.sub continuous_const)).mul continuous_const)
    (Units.continuous_val.sub continuous_const)

/-- The character `δ_P^{1/2}` of the parabolic subgroup `P_e`: the positive square root of the
modulus of conjugation by `P_e` on the closed subgroup `U_e = 1 + e B (1 - e)`, as a complex
character (`HaarModulus.closedHalfCharacter`). -/
def parabolicHalfModulus {e : B} (he : IsIdempotentElem e) : parabolicUnits F he →* ℂˣ :=
  haveI := locallyCompactSpace_units F (B := B)
  haveI := isTopologicalGroup_units F (B := B)
  HaarModulus.closedHalfCharacter (upperCornerUnits F he) (isClosed_upperCornerUnits F he)
    (parabolicUnits F he) (parabolicUnits_le_normalizer F he)

variable {V' : Type*} [AddCommGroup V'] [Module ℂ V'] {V'' : Type*} [AddCommGroup V'']
  [Module ℂ V'']

/-- The representation `p ↦ δ_P(p)^{1/2} σ'(e p e) ⊗ σ''((1 - e) p (1 - e))` of the parabolic
subgroup `P_e` on `V' ⊗ V''`. -/
def idempotentInducingRepresentation {e : B} (he : IsIdempotentElem e)
    (σ' : Representation ℂ (he.Corner)ˣ V') (σ'' : Representation ℂ (he.one_sub.Corner)ˣ V'') :
    Representation ℂ (parabolicUnits F he) (V' ⊗[ℂ] V'') :=
  Langlands.twist (parabolicHalfModulus F he)
    ((Representation.tprod (σ'.comp (MonoidHom.fst _ _)) (σ''.comp (MonoidHom.snd _ _))).comp
      (parabolicCornerHom F he))

/-- The normalized induced representation `Ind(Bˣ, P_e, σ' ⊗ σ'')`: right translation on the
smooth functions `f : Bˣ → V' ⊗ V''` with
`f(p g) = δ_P(p)^{1/2} (σ'(e p e) ⊗ σ''((1 - e) p (1 - e))) f(g)` for `p ∈ P_e`
(`Induction.smoothInduced`). -/
def idempotentInduced {e : B} (he : IsIdempotentElem e)
    (σ' : Representation ℂ (he.Corner)ˣ V') (σ'' : Representation ℂ (he.one_sub.Corner)ˣ V'') :
    Representation ℂ Bˣ (Induction.SmoothFunctions (parabolicUnits F he)
      (idempotentInducingRepresentation F he σ' σ'')) :=
  haveI := isTopologicalGroup_units F (B := B)
  Induction.smoothInduced (parabolicUnits F he) (idempotentInducingRepresentation F he σ' σ'')

end Topology

section Cuspidal

variable (F : Type*) [Field F] {B : Type*} [Ring B] [Algebra F B] {V : Type*} [AddCommGroup V]
  [Module ℂ V]

/-- The Jacquet-vanishing condition of Godement–Jacquet (2.13), for an arbitrary representation
`π` of `Bˣ`: for every idempotent `e ≠ 0, 1` of `B`, the vectors `π(u) v - v` with `u` in the
upper-corner subgroup `U_e = 1 + e B (1 - e)` of `P_e` span the whole space
(`Jacquet.Localization.relations` with the trivial character). For central simple `B` over a
nonarchimedean local field and admissible irreducible `π` it agrees with Godement–Jacquet's
absolute cuspidality (2.13). It imposes neither admissibility nor irreducibility; for a division
algebra `B` it is vacuous, and every admissible irreducible representation is absolutely
cuspidal in Godement–Jacquet's sense. -/
def IsAbsolutelyCuspidal (π : Representation ℂ Bˣ V) : Prop :=
  ∀ (e : B) (he : IsIdempotentElem e), e ≠ 0 → e ≠ 1 →
    Jacquet.Localization.relations π (upperCornerUnits F he) 1 = ⊤

end Cuspidal

end Langlands.GodementJacquet.SimpleAlgebra
