import Langlands.GroupTheory.UniversalCentralExtension
import Langlands.GroupTheory.ExtensionCentralPushoutKernel

/-!
# Transfer of a kernel homomorphism along a map of base groups

Let `π : S →* G` be a universal central extension, let `π' : S' →* C` be a central extension,
let `φ' : ker π' →* A` be a homomorphism to a commutative group and let `pr : G →* C` be any
homomorphism of base groups. Pushing out `π'` along `φ'` gives a central extension of `C` by
`A`; pulling it back along `pr` gives a central extension of `G` by `A`. Universality of `π`
gives a homomorphism from `S` to the pushout over `pr ∘ π`, and its restriction to the kernel of
`π` takes values in `A`. This is the homomorphism `kernelHom`.

Its values are computed from lifts: if `s ∈ S` and `s' ∈ S'` have the same image in `C`, the
lift of `s` is the image of `s'` up to an element of `A`, so the lift of a commutator
`⁅s, t⁆` is the image of `⁅s', t'⁆` (`lift_commutator`), and on the kernel `kernelHom` agrees
with `φ'` on every element whose lift is the image of a kernel element of `π'`
(`kernelHom_eq_of_lift_eq`).

The pullback step is the argument of Steinberg, *Lectures on Chevalley Groups* (AMS, 2016),
Chapter 7, fact (ix), printed p. 49: a universal central extension of `G` maps over any
homomorphism `G →* C` into any central extension of `C`. The pushout of a central extension
along a homomorphism of its kernel is `CentralPushout`.
-/

namespace Langlands.GroupTheory

open scoped commutatorElement

universe u

namespace CentralExtensionKernelTransfer

variable {S G S' C A : Type u} [Group S] [Group G] [Group S'] [Group C] [CommGroup A]
variable {π' : S' →* C} (hπ' : IsCentralExtension π') (φ' : π'.ker →* A)

/-- The kernel homomorphism, viewed as a map to the center of the commutative group `A`. -/
def centerHom : π'.ker →* Subgroup.center A :=
  φ'.codRestrict _ (fun _ => Subgroup.mem_center_iff.mpr (fun g => mul_comm g _))

/-- The pushout of the central extension `π'` along `φ'`. -/
abbrev Pushout : Type u :=
  CentralPushout hπ'.toGroupExtension hπ'.toGroupExtension_range_inl_le_center (centerHom φ')

/-- The projection of the pushout to `C`. -/
def pushoutProj : Pushout hπ' φ' →* C :=
  centralPushoutProjection hπ'.toGroupExtension hπ'.toGroupExtension_range_inl_le_center
    (centerHom φ')

/-- The inclusion of `A` in the pushout. -/
def pushoutInl : A →* Pushout hπ' φ' :=
  centralPushoutInl hπ'.toGroupExtension hπ'.toGroupExtension_range_inl_le_center
    (centerHom φ')

/-- The map from the middle group `S'` to the pushout. -/
def pushoutFromOld : S' →* Pushout hπ' φ' :=
  centralPushoutFromOld hπ'.toGroupExtension hπ'.toGroupExtension_range_inl_le_center
    (centerHom φ')

theorem pushoutProj_fromOld (s : S') : pushoutProj hπ' φ' (pushoutFromOld hπ' φ' s) = π' s :=
  rfl

theorem pushoutProj_inl (a : A) : pushoutProj hπ' φ' (pushoutInl hπ' φ' a) = 1 :=
  DFunLike.congr_fun (centralPushoutProjection_comp_inl hπ'.toGroupExtension
    hπ'.toGroupExtension_range_inl_le_center (centerHom φ')) a

theorem pushoutInl_injective : Function.Injective (pushoutInl hπ' φ') :=
  (centralPushoutExtension hπ'.toGroupExtension hπ'.toGroupExtension_range_inl_le_center
    (centerHom φ')).inl_injective

/-- On the kernel of `π'`, the map from `S'` is `φ'` followed by the inclusion of `A`. -/
theorem pushoutFromOld_ker (z : π'.ker) :
    pushoutFromOld hπ' φ' z = pushoutInl hπ' φ' (φ' z) :=
  (DFunLike.congr_fun (centralPushout_agree hπ'.toGroupExtension
    hπ'.toGroupExtension_range_inl_le_center (centerHom φ')) z).symm

theorem pushoutInl_mem_center (a : A) : pushoutInl hπ' φ' a ∈ Subgroup.center (Pushout hπ' φ') :=
  centralPushoutExtension_central hπ'.toGroupExtension hπ'.toGroupExtension_range_inl_le_center
    (centerHom φ') (fun d d' => mul_comm d d') ⟨a, rfl⟩

theorem exists_eq_pushoutInl {e : Pushout hπ' φ'} (he : pushoutProj hπ' φ' e = 1) :
    ∃ a : A, pushoutInl hπ' φ' a = e := by
  have hmem : e ∈ (centralPushoutExtension hπ'.toGroupExtension
      hπ'.toGroupExtension_range_inl_le_center (centerHom φ')).rightHom.ker := he
  rw [← (centralPushoutExtension hπ'.toGroupExtension
    hπ'.toGroupExtension_range_inl_le_center (centerHom φ')).range_inl_eq_ker_rightHom] at hmem
  exact hmem

/-- The pushout is a central extension of `C`. -/
theorem isCentralExtension_pushoutProj : IsCentralExtension (pushoutProj hπ' φ') := by
  refine ⟨fun c => ?_, fun e he => ?_⟩
  · obtain ⟨s, rfl⟩ := hπ'.1 c
    exact ⟨pushoutFromOld hπ' φ' s, rfl⟩
  · obtain ⟨a, rfl⟩ := exists_eq_pushoutInl hπ' φ' he
    exact pushoutInl_mem_center hπ' φ' a

variable (pr : G →* C)

/-- The pullback of the pushout along `pr : G →* C`. -/
def pullback : Subgroup (G × Pushout hπ' φ') :=
  (pr.comp (MonoidHom.fst G (Pushout hπ' φ'))).eqLocus
    ((pushoutProj hπ' φ').comp (MonoidHom.snd G (Pushout hπ' φ')))

/-- The projection of the pullback to `G`. -/
def pullbackProj : pullback hπ' φ' pr →* G :=
  (MonoidHom.fst G (Pushout hπ' φ')).comp (pullback hπ' φ' pr).subtype

/-- The pullback is a central extension of `G`. -/
theorem isCentralExtension_pullbackProj : IsCentralExtension (pullbackProj hπ' φ' pr) := by
  refine ⟨fun g => ?_, fun x hx => ?_⟩
  · obtain ⟨s, hs⟩ := hπ'.1 (pr g)
    exact ⟨⟨(g, pushoutFromOld hπ' φ' s), by
      change pr g = pushoutProj hπ' φ' (pushoutFromOld hπ' φ' s)
      rw [pushoutProj_fromOld, hs]⟩, rfl⟩
  · obtain ⟨⟨g, e⟩, hge⟩ := x
    have hg : g = 1 := hx
    subst hg
    have he : pushoutProj hπ' φ' e = 1 := by
      have h : pr 1 = pushoutProj hπ' φ' e := hge
      rw [← h, map_one]
    have hc := Subgroup.mem_center_iff.mp
      (show e ∈ Subgroup.center (Pushout hπ' φ') by
        obtain ⟨a, rfl⟩ := exists_eq_pushoutInl hπ' φ' he
        exact pushoutInl_mem_center hπ' φ' a)
    rw [Subgroup.mem_center_iff]
    rintro ⟨⟨g', e'⟩, _⟩
    apply Subtype.ext
    change ((g', e') * (1, e) : G × Pushout hπ' φ') = (1, e) * (g', e')
    ext
    · simp
    · exact hc e'

variable {π : S →* G} (hπ : IsUniversalCentralExtension.{u} π)

/-- The homomorphism from `S` to the pushout lying over `pr ∘ π`, given by universality. -/
noncomputable def lift : S →* Pushout hπ' φ' :=
  (MonoidHom.snd G (Pushout hπ' φ')).comp ((pullback hπ' φ' pr).subtype.comp
    (hπ.lift (pullbackProj hπ' φ' pr) (isCentralExtension_pullbackProj hπ' φ' pr)))

theorem pushoutProj_lift (s : S) : pushoutProj hπ' φ' (lift hπ' φ' pr hπ s) = pr (π s) := by
  let y := hπ.lift (pullbackProj hπ' φ' pr) (isCentralExtension_pullbackProj hπ' φ' pr) s
  have hy : pr (y : G × Pushout hπ' φ').1 = pushoutProj hπ' φ' (y : G × Pushout hπ' φ').2 :=
    y.2
  have h1 : (y : G × Pushout hπ' φ').1 = π s :=
    hπ.lift_apply (pullbackProj hπ' φ' pr) (isCentralExtension_pullbackProj hπ' φ' pr) s
  change pushoutProj hπ' φ' (y : G × Pushout hπ' φ').2 = pr (π s)
  rw [← hy, h1]

/-- The lift of `s` is the image of any `s'` with the same image in `C`, up to `A`. -/
theorem exists_lift_eq (s : S) (s' : S') (h : π' s' = pr (π s)) :
    ∃ a : A, lift hπ' φ' pr hπ s = pushoutFromOld hπ' φ' s' * pushoutInl hπ' φ' a := by
  have hker : pushoutProj hπ' φ' ((pushoutFromOld hπ' φ' s')⁻¹ * lift hπ' φ' pr hπ s) = 1 := by
    rw [map_mul, map_inv, pushoutProj_fromOld, pushoutProj_lift, h, inv_mul_cancel]
  obtain ⟨a, ha⟩ := exists_eq_pushoutInl hπ' φ' hker
  exact ⟨a, by rw [ha, mul_inv_cancel_left]⟩

/-- The lift of a commutator is the image of the commutator of any elements of `S'` with the
same images in `C`. -/
theorem lift_commutator (s t : S) (s' t' : S') (hs : π' s' = pr (π s))
    (ht : π' t' = pr (π t)) :
    lift hπ' φ' pr hπ ⁅s, t⁆ = pushoutFromOld hπ' φ' ⁅s', t'⁆ := by
  rw [map_commutatorElement, map_commutatorElement]
  apply (isCentralExtension_pushoutProj hπ' φ').commutatorElement_eq_of_map_eq
  · rw [pushoutProj_lift, pushoutProj_fromOld, hs]
  · rw [pushoutProj_lift, pushoutProj_fromOld, ht]

theorem lift_mem_range (z : π.ker) :
    lift hπ' φ' pr hπ z ∈ (pushoutInl hπ' φ').range := by
  have h : pushoutProj hπ' φ' (lift hπ' φ' pr hπ z) = 1 := by
    rw [pushoutProj_lift, z.2, map_one]
  obtain ⟨a, ha⟩ := exists_eq_pushoutInl hπ' φ' h
  exact ⟨a, ha⟩

/-- The homomorphism from the kernel of the universal central extension `π` to `A`. -/
noncomputable def kernelHom : π.ker →* A :=
  (MonoidHom.ofInjective (pushoutInl_injective hπ' φ')).symm.toMonoidHom.comp
    (((lift hπ' φ' pr hπ).comp π.ker.subtype).codRestrict _ (lift_mem_range hπ' φ' pr hπ))

theorem pushoutInl_kernelHom (z : π.ker) :
    pushoutInl hπ' φ' (kernelHom hπ' φ' pr hπ z) = lift hπ' φ' pr hπ z := by
  have h := MonoidHom.apply_ofInjective_symm (pushoutInl_injective hπ' φ')
    ((((lift hπ' φ' pr hπ).comp π.ker.subtype).codRestrict _ (lift_mem_range hπ' φ' pr hπ)) z)
  exact h

/-- If the lift of a kernel element of `π` is the image of a kernel element of `π'`, then
`kernelHom` takes the value of `φ'` there. -/
theorem kernelHom_eq_of_lift_eq (z : π.ker) (z' : π'.ker)
    (h : lift hπ' φ' pr hπ z = pushoutFromOld hπ' φ' z') :
    kernelHom hπ' φ' pr hπ z = φ' z' := by
  apply pushoutInl_injective hπ' φ'
  rw [pushoutInl_kernelHom, h, pushoutFromOld_ker]

/-- On a commutator in the kernel, `kernelHom` agrees with `φ'` on the commutator of any
elements with the same images in `C`. -/
theorem kernelHom_commutator (s t : S) (s' t' : S') (hs : π' s' = pr (π s))
    (ht : π' t' = pr (π t)) (hz : ⁅s, t⁆ ∈ π.ker) (hz' : ⁅s', t'⁆ ∈ π'.ker) :
    kernelHom hπ' φ' pr hπ ⟨⁅s, t⁆, hz⟩ = φ' ⟨⁅s', t'⁆, hz'⟩ :=
  kernelHom_eq_of_lift_eq hπ' φ' pr hπ _ _ (lift_commutator hπ' φ' pr hπ s t s' t' hs ht)

end CentralExtensionKernelTransfer

end Langlands.GroupTheory
