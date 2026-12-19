import Langlands.GroupScheme.SL2CentralExtension.Uniqueness
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # Rigidity of homomorphisms from semisimple groups through central kernels -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- Homomorphisms out of a group scheme all of whose points are fppf-locally
commutators are determined by their composite with a homomorphism whose full
kernel is central. -/
theorem eq_of_comp_eq_of_locallyCommutator {S : Scheme.{u}} {C H G : GroupScheme S}
    (hC : ∀ (T : Over S) (x : T ⟶ C.X), RelativeDerived.LocallyCommutator x)
    (q : H ⟶ G) (hq : IsCentral (kernelι q)) {a b : C ⟶ H}
    (hab : a ≫ q = b ≫ q) : a = b := by
  have hp : a.hom.hom ≫ q.hom.hom = b.hom.hom ≫ q.hom.hom :=
    congrArg (fun f : C ⟶ G => f.hom.hom) hab
  apply hom_ext_points
  intro T x
  obtain ⟨𝒰, h𝒰⟩ := hC T x
  apply RelativeDerived.fppfCover_hom_ext 𝒰
  intro i
  let U : Over S := Over.mk (𝒰.f i ≫ T.hom)
  let F : (U ⟶ C.X) →* (U ⟶ H.X) := ((yonedaGrp.map a).app (op U)).hom
  let F' : (U ⟶ C.X) →* (U ⟶ H.X) := ((yonedaGrp.map b).app (op U)).hom
  have hc (y : U ⟶ C.X) : F y * (F' y)⁻¹ ∈ Subgroup.center (U ⟶ H.X) := by
    have hk : (F y * (F' y)⁻¹) ≫ q.hom.hom = 1 := by
      rw [MonObj.mul_comp, GrpObj.inv_comp]
      change ((y ≫ a.hom.hom) ≫ q.hom.hom) *
        (((y ≫ b.hom.hom) ≫ q.hom.hom)⁻¹) = 1
      rw [Category.assoc, Category.assoc, hp, mul_inv_cancel]
    obtain ⟨z, hz⟩ := (mem_range_kernelι_iff q _).mpr hk
    rw [← hz]
    exact Subgroup.mem_center_iff.mpr
      (fun c => (commute_of_mem_center (hq U z) c).eq.symm)
  have he := SL2CentralExtension.eq_on_commutator_of_centralDifference F F' hc
    ((Over.homMk (𝒰.f i) rfl : U ⟶ T) ≫ x) (h𝒰 i)
  change ((Over.homMk (𝒰.f i) rfl : U ⟶ T) ≫ x) ≫ a.hom.hom =
    ((Over.homMk (𝒰.f i) rfl : U ⟶ T) ≫ x) ≫ b.hom.hom at he
  simpa only [Category.assoc] using he

/-- **Rigidity through central kernels.** Let `C` be a reductive group scheme over
any scheme `S` whose geometric fibres are semisimple, and let `q : H ⟶ G` be a
homomorphism whose full scheme-theoretic kernel is central. Two homomorphisms
`a b : C ⟶ H` with `a ≫ q = b ≫ q` are equal. -/
theorem eq_of_comp_eq_of_isCentral_kernelι {S : Scheme.{u}} {C H G : GroupScheme S}
    (hC : IsReductive C) (hss : ∀ s : S, IsSemisimple (geometricFiber C s))
    (q : H ⟶ G) (hq : IsCentral (kernelι q)) {a b : C ⟶ H}
    (hab : a ≫ q = b ≫ q) : a = b :=
  eq_of_comp_eq_of_locallyCommutator (relativeSemisimpleFppfPerfect S C hC hss) q hq hab

/-- Over a central isogeny, isomorphisms out of a reductive group with semisimple
geometric fibres are unique: two isomorphisms `e₁ e₂ : C ≅ C'` with
`e₁.hom ≫ π' = e₂.hom ≫ π'` are equal. -/
theorem iso_ext_of_isCentral_kernelι {S : Scheme.{u}} {C C' G : GroupScheme S}
    (hC : IsReductive C) (hss : ∀ s : S, IsSemisimple (geometricFiber C s))
    (π' : C' ⟶ G) (hπ' : IsCentral (kernelι π')) {e₁ e₂ : C ≅ C'}
    (h : e₁.hom ≫ π' = e₂.hom ≫ π') : e₁ = e₂ :=
  Iso.ext (eq_of_comp_eq_of_isCentral_kernelι hC hss π' hπ' h)

end Langlands.GroupScheme
