import Langlands.Covering.KazhdanPatterson.KPEllipticPowerIndex
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.BaseChange.WeylTorusNormImage
import Langlands.LocalField.FiniteExtension

/-! # The power and scalar index in a rational elliptic torus -/

namespace Langlands.KazhdanPatterson

open BaseChange JacquetLanglands
open GeneralLinear (scalar)

private theorem torus_units {F : Type} [Field F] {r : ℕ} (hr : 0 < r)
    (T : WeylTorus F r) (g : GeneralLinear r F) (hg : IsRegularElliptic g)
    (ht : glCentralizer g = T.val) :
    ∃ e : (AdjoinRoot g.val.charpoly)ˣ ≃* T.val, ∀ u : Fˣ,
      (e (Units.map (algebraMap F (AdjoinRoot g.val.charpoly)).toMonoidHom u)).val = scalar u := by
  let E := AdjoinRoot g.val.charpoly
  let : Fact (Irreducible g.val.charpoly) := ⟨hg.2⟩
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  let f := charpolyRootEvaluation g.val
  let j := Units.map f.toMonoidHom
  obtain ⟨_, _, hi, hcomm⟩ := regularMatrixCentralizerAlgebra F r g.val hg.1
  have hm (x : Eˣ) : j x ∈ T.val := by
    rw [← ht, glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact Units.ext ((hcomm _).mp ⟨x.val, rfl⟩).eq
  let h := j.codRestrict T.val hm
  have hi' : Function.Injective h := by
    intro x y he
    exact Units.ext (hi (congrArg (fun t : T.val => t.val.val) he))
  have hs : Function.Surjective h := by
    intro t
    have ht' : t.val ∈ glCentralizer g := ht.symm ▸ t.property
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at ht'
    obtain ⟨x, hx⟩ := (hcomm t.val.val).mpr (Commute.map ht' (Units.coeHom _))
    have hx0 : x ≠ 0 := by
      intro he
      rw [he, map_zero] at hx
      exact t.val.ne_zero hx.symm
    exact ⟨Units.mk0 x hx0, Subtype.ext (Units.ext hx)⟩
  exact ⟨MulEquiv.ofBijective h ⟨hi', hs⟩, fun u => Units.ext (f.commutes u.val)⟩

/-- Index of the subgroup of the rational elliptic torus formed from powers
and scalars with the covering center exponent. -/
def KPEllipticTorusIndexStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n],
    0 < r → (primitiveRoots n F).Nonempty → ∀ (c : ℤ) (T : WeylTorus F r),
    (∃ g, IsRegularElliptic g ∧ glCentralizer g = T.val) → ∀ U : Subgroup T.val,
    (∀ t : T.val, t ∈ U ↔ ∃ (y : T.val) (u : Fˣ),
      y.val ^ n * scalar (u ^ scalarCenterExponent n r c) = t.val) →
    U.FiniteIndex ∧ 0 < kpCharacterLiftConstant F r n c ∧
      (U.index : ℝ) = ((n : ℝ) / kpCharacterLiftConstant F r n c) ^ 2

theorem kpEllipticTorusIndex : KPEllipticTorusIndexStatement := by
  intro F _ _ _ _ _ r n _ hr hζ c T hT U hU
  obtain ⟨g, hg, ht⟩ := hT
  let E := AdjoinRoot g.val.charpoly
  let : Fact (Irreducible g.val.charpoly) := ⟨hg.2⟩
  have hd : Module.finrank F E = r := (regularMatrixCentralizerAlgebra F r g.val hg.1).2.1
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (hd.symm ▸ hr)
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  have : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : NontriviallyNormedField E := LocalField.FiniteExtension.normedField F E
  let : NormedAlgebra F E := LocalField.FiniteExtension.normedAlgebra F E
  let : ValuativeRel E := LocalField.FiniteExtension.valuativeRel F E
  have : IsNonarchimedeanLocalField E := LocalField.FiniteExtension.isLocalField F E
  have : IsModuleTopology F E := isModuleTopologyOfFiniteDimensional
  obtain ⟨e, he⟩ := torus_units hr T g hg ht
  let P := (powMonoidHom (α := Eˣ) n).range
  let Z := ((Units.map (algebraMap F E).toMonoidHom).comp
    (powMonoidHom (scalarCenterExponent n r c))).range
  have heq : U.comap e.toMonoidHom = P ⊔ Z := by
    ext x
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, hU, Subgroup.mem_sup]
    constructor
    · rintro ⟨y, u, hy⟩
      obtain ⟨z, rfl⟩ := e.surjective y
      refine ⟨z ^ n, ⟨z, rfl⟩, _, ⟨u, rfl⟩, e.injective (Subtype.ext ?_)⟩
      rw [map_mul, map_pow, Subgroup.coe_mul, Subgroup.coe_pow, MonoidHom.comp_apply,
        powMonoidHom_apply, he]
      exact hy
    · rintro ⟨_, ⟨z, rfl⟩, _, ⟨u, rfl⟩, rfl⟩
      exact ⟨e z, u, by rw [map_mul, MonoidHom.comp_apply, powMonoidHom_apply,
        powMonoidHom_apply, map_pow e, Subgroup.coe_mul, Subgroup.coe_pow, he]⟩
  have hi := U.index_comap_of_surjective (f := e.toMonoidHom) e.surjective
  rw [heq] at hi
  obtain ⟨hf, hp, hi'⟩ := kpEllipticPowerIndex F E r n hd hζ c
  exact ⟨⟨hi ▸ hf.index_ne_zero⟩, hp, by rw [← hi]; exact hi'⟩

end Langlands.KazhdanPatterson
