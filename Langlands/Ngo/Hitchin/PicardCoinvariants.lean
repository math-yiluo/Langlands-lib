import Langlands.Ngo.Hitchin.QuotientReduction
import Langlands.Ngo.Hitchin.PicardAdditive
import Langlands.Ngo.Hitchin.CameralComponentDual

/-! # Picard components from degree relations on a finite power -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry TopologicalSpace Representation
open Langlands.GroupScheme
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  {Γ : Type v} [Group Γ] [Fintype Γ] {N : Type w} [AddCommGroup N]
  {W J K : CommGroupScheme X.left}
  [IsAffineHom W.X.hom] [Smooth W.X.hom] [IsAffineHom J.X.hom] [Smooth J.X.hom]
  [IsAffineHom K.X.hom] [Smooth K.X.hom]

/-- A map from a power whose individual coordinates induce the differences
of the action on degrees. No quotient group is part of these data. -/
structure DegreeRelations (ρ : Representation ℤ Γ N) (r : W ⟶ J) where
  power : PowerCoordinates J W Γ
  degree : picardComponents X J ≃+ N
  relation : ∀ g x, degree (picardComponentsMap X (power.single g ≫ r) x) =
    ρ g (degree x) - degree x

namespace DegreeRelations

variable {X} {ρ : Representation ℤ Γ N} {r : W ⟶ J} {q : J ⟶ K}

/-- Relations obtained by subtracting the identity from endomorphisms
which act on the degrees through the representation. -/
def ofAction (C : PowerCoordinates J W Γ) (d : picardComponents X J ≃+ N)
    (a : Γ → (J ⟶ J)) (ha : ∀ g x, d (picardComponentsMap X (a g) x) = ρ g (d x))
    (hr : ∀ g, C.single g ≫ r = a g - 𝟙 J) : DegreeRelations X ρ r where
  power := C
  degree := d
  relation g x := by rw [hr, picardComponentsMap_sub, picardComponentsMap_id, map_sub, ha]

variable (D : DegreeRelations X ρ r)

/-- The degree modulo the group action kills the entire image of the relation map. -/
theorem mk_relation (y : picardComponents X W) :
    Coinvariants.mk ρ (D.degree (picardComponentsMap X r y)) = 0 := by
  rw [← D.power.decompose y, map_sum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro g _
  rw [← picardComponentsMap_comp, D.relation, map_sub, Coinvariants.mk_self_apply, sub_self]

/-- Extension to the target expressed in degree coordinates. -/
def extend (q : J ⟶ K) : N →+ picardComponents X K :=
  (picardComponentsMap X q).comp D.degree.symm.toAddMonoidHom

omit [IsAffineHom W.X.hom] [Smooth W.X.hom] in
theorem extend_degree (x : picardComponents X J) :
    D.extend q (D.degree x) = picardComponentsMap X q x := by
  change picardComponentsMap X q (D.degree.symm (D.degree x)) = _
  rw [AddEquiv.symm_apply_apply]

variable (he : (picardComponentsMap X q).ker = (picardComponentsMap X r).range)

include he in
theorem invariant (g : Γ) (n : N) : D.extend q (ρ g n) = D.extend q n := by
  obtain ⟨x, rfl⟩ := D.degree.surjective n
  rw [← sub_eq_zero, ← map_sub, ← D.relation, extend_degree, picardComponentsMap_comp]
  apply AddMonoidHom.mem_ker.mp
  rw [he]
  exact ⟨_, rfl⟩

/-- The comparison on the quotient of degrees. -/
def fromCoinvariants : ρ.Coinvariants →+ picardComponents X K :=
  (Coinvariants.lift ρ (D.extend q).toIntLinearMap (fun g =>
    LinearMap.ext (fun n => D.invariant he g n))).toAddMonoidHom

theorem fromCoinvariants_mk (n : N) :
    D.fromCoinvariants he (Coinvariants.mk ρ n) = D.extend q n := rfl

theorem injective : Function.Injective (D.fromCoinvariants he) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  obtain ⟨n, rfl⟩ := Coinvariants.mk_surjective ρ c
  obtain ⟨x, rfl⟩ := D.degree.surjective n
  rw [fromCoinvariants_mk, extend_degree, ← AddMonoidHom.mem_ker, he] at hc
  obtain ⟨y, rfl⟩ := hc
  exact D.mk_relation y

/-- Right exactness gives the component isomorphism in the direction from
components to coinvariants. -/
def equiv (hs : Function.Surjective (picardComponentsMap X q)) :
    picardComponents X K ≃+ ρ.Coinvariants :=
  (AddEquiv.ofBijective (D.fromCoinvariants he) ⟨D.injective he, by
    intro y
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨Coinvariants.mk ρ (D.degree x), D.extend_degree x⟩⟩).symm

theorem projection (hs : Function.Surjective (picardComponentsMap X q)) (x : picardComponents X J) :
    cocharacterProjection (D.equiv he hs) (D.degree x) = picardComponentsMap X q x :=
  D.extend_degree x

section Neutral

variable [IsAlgClosed k] [LocallyOfFiniteType X.hom] [IrreducibleSpace X.left]
  [NoetherianSpace X.left] {H L : CommGroupScheme X.left}
  [IsAffineHom H.X.hom] [Smooth H.X.hom] [IsAffineHom L.X.hom] [Smooth L.X.hom]
  {f : H ⟶ J} [Mono (CommGroupScheme.groupHom f).hom.hom] {j : L ⟶ H} {p : W ⟶ L}
  (A : ReductionAtlas X q) (B : ReductionAtlas X p)
  (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (CommGroupScheme.groupHom f))
    (CommGroupScheme.groupHom q)) (h : NeutralInclusion j) (hr : r = p ≫ j ≫ f)

include A B hq h hr in
theorem exact_of_neutral : (picardComponentsMap X q).ker = (picardComponentsMap X r).range := by
  rw [A.ker_eq_neutral_range hq h, hr]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := B.surjective z
    exact ⟨w, picardComponentsMap_comp X p (j ≫ f) w⟩
  · rintro ⟨w, rfl⟩
    exact ⟨_, (picardComponentsMap_comp X p (j ≫ f) w).symm⟩

/-- A quotient with a lifted chart and a presentation of the neutral kernel
by another lifted chart give the coinvariant calculation. -/
def neutralEquiv : picardComponents X K ≃+ ρ.Coinvariants :=
  D.equiv (exact_of_neutral A B hq h hr) A.surjective

theorem neutral_projection (x : picardComponents X J) :
    cocharacterProjection (D.neutralEquiv A B hq h hr) (D.degree x) = picardComponentsMap X q x :=
  D.extend_degree x

end Neutral
end DegreeRelations
end Langlands.Ngo.Hitchin
