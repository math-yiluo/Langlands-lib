import Langlands.Endoscopy.LieKernel.RelativeSUChoice
import Langlands.Endoscopy.LieKernel.RelativeQuotientComparison

/-! # Relative values for a fixed pair of diagrams -/

noncomputable section

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality TransferFactor LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H} {y y' : Space H} {x x' : Space G}
  {d : C.Diagram y x} {d' : C.Diagram y' x'}
  {U V : CommGroupScheme (Spec (CommRingCat.of F))}
  {l : d.choice.scTorus ⟶ U} {r : d'.choice.scTorus ⟶ U}
  {l' : d.choice.scTorus ⟶ V} {r' : d'.choice.scTorus ⟶ V}

/-- The two characters agree under any map respecting the two quotient presentations. -/
theorem FactorChoice.isDualPullback (c : FactorChoice d) (c' : FactorChoice d')
    (hC : C.CarriesRoots) (hq : IsInvariantQuotient F K d.choice.scInclusion d'.choice.scInclusion l r)
    (f : U ⟶ V) (hl : l ≫ f = l') (hr : r ≫ f = r')
    {κ : fixedDual (torusAction F K U)} {κ' : fixedDual (torusAction F K V)}
    (hκ : IsSUElement C.sc C.pinS C.pinH C.ell.toAddMonoidHom d.target.Z.i d.target.Z.maximal
      d'.target.Z.i d'.target.Z.maximal d.target.Y.i d'.target.Y.i
      d.target.a.hom d'.target.a.hom l r c.sT c'.sT κ.val)
    (hκ' : IsSUElement C.sc C.pinS C.pinH C.ell.toAddMonoidHom d.target.Z.i d.target.Z.maximal
      d'.target.Z.i d'.target.Z.maximal d.target.Y.i d'.target.Y.i
      d.target.a.hom d'.target.a.hom l' r' c.sT c'.sT κ'.val) :
    IsDualPullback F K f κ κ' := by
  obtain ⟨χ, hχ⟩ := exists_isDualPullback f κ'
  suffices κ = χ by rwa [this]
  refine Subtype.ext (c.sU_eq c' hC hq hκ (κ' := χ.val) ?_)
  obtain ⟨p, q, e, e', u, v, g, g', φ, he, he', hg, hg', hc, hc', hφ, hL, hR, hs⟩ := hκ'
  refine ⟨p, q, e, e', u, v, g, g', φ, he, he', hg, hg', hc, hc', hφ, ?_, ?_, ?_⟩
  · intro ν
    rw [hχ, Category.assoc, ← Functor.map_comp, hl, hL]
  · intro ν
    rw [hχ, Category.assoc, ← Functor.map_comp, hr, hR]
  · intro m ν n hn hm
    rw [hχ]
    apply hs _ ν n hn
    rw [← Preadditive.zsmul_comp, hm, Preadditive.sub_comp, Category.assoc, Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, hl, hr]

/-- The two diagrams determine the relative value independently of the chosen factors,
quotient, cocycle and dual element. -/
theorem RelativeValue.eq_of_same_diagrams (hC : C.CarriesRoots) {v w : ℂ}
    (hv : RelativeValue d d' v) (hw : RelativeValue d d' w) : v = w := by
  obtain ⟨c, c', U, l, r, z, hz, κ, t, hq, hrel, hκ, ht, rfl⟩ := hv
  obtain ⟨b, b', V, l', r', z', hz', κ', t', hq', hrel', hκ', ht', rfl⟩ := hw
  have hS := C.sc.isCover.isConnectedReductive
  have hL := d.choice.scPreimage_isTorus
  have hR := d'.choice.scPreimage_isTorus
  let f := (hq.isoOfSameInclusions hq' hL hR).hom
  obtain ⟨hl, hr⟩ := hq.isoOfSameInclusions_fac hq' hL hR
  rw [b.sT_eq c, b'.sT_eq c'] at hκ'
  have hp := c.isDualPullback c' hC hq f hl hr hκ hκ'
  have he := hasTorusValue_torusH1Map hq.isTorus hq'.isTorus f hp ht
  rw [RelativeCocycle.map_class_eq f hl hr hrel hrel' hz hz'] at he
  have hval := (existsUnique_hasTorusValue F K V hq'.isTorus κ' (lcClass z' hz')).unique he ht'
  rw [hval, c.I_eq b hS, c'.I_eq b' hS]

/-- The relative factor of two diagrams, defined whenever a relative value exists. -/
def Diagram.relativeFactor (d : C.Diagram y x) (d' : C.Diagram y' x')
    (h : ∃ v, RelativeValue d d' v) : ℂ := Classical.choose h

/-- Under root compatibility, the relative factor has precisely the defining relation
`RelativeValue` as its graph. -/
theorem Diagram.relativeFactor_eq_iff (hC : C.CarriesRoots) (h : ∃ v, RelativeValue d d' v)
    (v : ℂ) : d.relativeFactor d' h = v ↔ RelativeValue d d' v := by
  have hv : RelativeValue d d' (d.relativeFactor d' h) := Classical.choose_spec h
  exact ⟨fun e => e ▸ hv, RelativeValue.eq_of_same_diagrams hC hv⟩

end Langlands.Endoscopy.LieTrace.OrdinaryContext
