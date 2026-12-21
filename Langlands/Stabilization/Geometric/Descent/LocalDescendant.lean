import Langlands.Stabilization.Geometric.Descent.LocalLifts

/-! # Realizing the local descendant on a component of a K-group -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent

private theorem centralizer_section {K : Type u} [Field K] [CharZero K]
    {A B : GroupScheme (Spec (CommRingCat.of K))}
    (hB : IsConnectedReductive B) (x : rationalPoints B) (p : A ⟶ B)
    (a : rationalPoints A) (ha : a ∈ (rationalPoints.map (descendantι hB x p)).range) :
    ∃ b, rationalPoints.map (fullCentralizer hB x).hom b = rationalPoints.map p a := by
  change a ∈ (SubgroupFunctor.range (descendantι hB x p)).carrier (𝟙_ _) at ha
  rw [range_descendantι, SubgroupFunctor.mem_comap, SubgroupFunctor.mem_range] at ha
  obtain ⟨y, hy⟩ := ha
  rw [neutralι, Grp.comp_hom_hom, ← Category.assoc] at hy
  exact ⟨_, hy⟩

variable {F : Type u} [Field F] [NumberField F] {G Q H : GlobalKGroup F}
    {S : Finset (Place F)} {j : G.Indices S}

/-- Local inclusions of a chosen component presenting the actual inverse images
of the neutral centralizers as subgroup functors over all completions in `S`. -/
structure LocalDescendant (q : GlobalCentralExtension G Q)
    (x : Q.ComponentPoints S (q.indicesAt S j)) (k : H.Indices S) where
  map : ∀ v : S, ((H.localGroup v.val).component (k v)).G ⟶
    ((G.localGroup v.val).component (j v)).G
  represents : ∀ v : S, (SubgroupFunctor.range (descendantι
    ((Q.localGroup v.val).component (q.indicesAt S j v)).reductive (x v)
    ((q.localExtension v.val).map (j v)))).IsRepresentedBy (map v)

namespace LocalDescendant

variable {q : GlobalCentralExtension G Q} {x : Q.ComponentPoints S (q.indicesAt S j)}
    {k : H.Indices S} (d : LocalDescendant q x k)

/-- The componentwise inclusion at the places in `S`. -/
def inclusion : H.ComponentPoints S k →* G.ComponentPoints S j where
  toFun a v := rationalPoints.map (d.map v) (a v)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem inclusion_injective : Function.Injective d.inclusion := by
  intro a b h
  funext v
  let := (d.represents v).1
  exact (cancel_mono (d.map v).hom.hom).mp (congrFun h v)

theorem mem_range_iff (v : S) (a : ((G.localGroup v.val).component (j v)).points) :
    a ∈ (rationalPoints.map (d.map v)).range ↔ a ∈ (rationalPoints.map (descendantι
      ((Q.localGroup v.val).component (q.indicesAt S j v)).reductive (x v)
      ((q.localExtension v.val).map (j v)))).range := by
  change a ∈ (SubgroupFunctor.range (d.map v)).carrier (𝟙_ _) ↔ _
  rw [(d.represents v).2]
  rfl

theorem inclusion_mem (a : H.ComponentPoints S k) : d.inclusion a ∈ localLifts q x := by
  choose c hc using fun v : S => centralizer_section _ _ _ _
    ((d.mem_range_iff v (d.inclusion a v)).mp ⟨a v, rfl⟩)
  exact ⟨c, funext hc⟩

/-- Factor the inclusion through the kernel of the lifted component projection. -/
def toKernel : H.ComponentPoints S k →* (localLiftProjection q x).ker where
  toFun a := ⟨⟨d.inclusion a, d.inclusion_mem a⟩,
    (mem_ker_localLiftProjection q x _).mpr fun v =>
      (d.mem_range_iff v _).mp ⟨a v, rfl⟩⟩
  map_one' := Subtype.ext (Subtype.ext (map_one d.inclusion))
  map_mul' a b := Subtype.ext (Subtype.ext (map_mul d.inclusion a b))

theorem toKernel_bijective : Function.Bijective d.toKernel := by
  constructor
  · intro a b h
    exact d.inclusion_injective (congrArg (fun t : (localLiftProjection q x).ker => t.val.val) h)
  · intro g
    have hg := (mem_ker_localLiftProjection q x g.val).mp g.property
    choose a ha using fun v : S => (d.mem_range_iff v _).mpr (hg v)
    exact ⟨a, Subtype.ext (Subtype.ext (funext ha))⟩

/-- Identification used to evaluate descendant tests on the kernel. -/
def pointsEquiv : H.ComponentPoints S k ≃* (localLiftProjection q x).ker :=
  MulEquiv.ofBijective d.toKernel d.toKernel_bijective

theorem pointsEquiv_apply (a : H.ComponentPoints S k) :
    (d.pointsEquiv a).val.val = d.inclusion a := rfl

/-- The conjugate in the chosen component maps to the ambient conjugate. -/
theorem inclusion_conjugate (g : localLifts q x) (a : H.ComponentPoints S k) :
    d.inclusion (d.pointsEquiv.symm (localLiftConjugation q x g (d.pointsEquiv a))) =
      MulAut.conj g.val (d.inclusion a) := by
  rw [← d.pointsEquiv_apply, MulEquiv.apply_symm_apply, localLiftConjugation_apply,
    d.pointsEquiv_apply]

end LocalDescendant
end Langlands.Stabilization.Geometric.Descent
