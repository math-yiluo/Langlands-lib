import Langlands.Ngo.Local.InertiaImageTransport

/-! # Naturality and arithmetic action on the dual of an image -/

noncomputable section

namespace Langlands.Ngo.Local

open CategoryTheory _root_.AlgebraicGeometry Representation
open Langlands.GroupScheme.Diagonalizable

universe t u v

variable {I : Type t} [Group I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  {ρ : Representation ℤ I M} {τ : Representation ℤ I N} (f : ρ.IntertwiningMap τ)

/-- Transport the image by a square of maps in which the right vertical arrow
intertwines the actions via the map on inertia. -/
theorem inertiaImage_map_exists {J : Type v} [Group J] {M' N' : Type u}
    [AddCommGroup M'] [AddCommGroup N'] {ρ' : Representation ℤ J M'}
    {τ' : Representation ℤ J N'} (f' : ρ'.IntertwiningMap τ')
    (δ : I →* J) (α : M →+ M') (β : N →+ N')
    (hβ : ∀ i n, β (τ i n) = τ' (δ i) (β n)) (hsq : ∀ m, β (f m) = f' (α m)) :
    ∃! h : inertiaImage f →+ inertiaImage f',
      h.comp (inertiaImageProjection f) = (inertiaImageProjection f').comp α := by
  let b := Coinvariants.lift τ ((Coinvariants.mk τ').comp β.toIntLinearMap) (by
    intro i
    apply LinearMap.ext
    intro n
    change Coinvariants.mk τ' (β (τ i n)) = Coinvariants.mk τ' (β n)
    rw [hβ, Coinvariants.mk_self_apply])
  have hb (m : M) : b (inertiaImageProjection f m).val =
      (inertiaImageProjection f' (α m)).val := by
    change Coinvariants.mk τ' (β (f m)) = Coinvariants.mk τ' (f' (α m))
    rw [hsq]
  let h : inertiaImage f →+ inertiaImage f' :=
    (b.toAddMonoidHom.comp (inertiaImage f).subtype).codRestrict (inertiaImage f') (by
      intro y
      obtain ⟨m, rfl⟩ := inertiaImageProjection_surjective f y
      change b (inertiaImageProjection f m).val ∈ inertiaImage f'
      rw [hb]
      exact (inertiaImageProjection f' (α m)).property)
  have hh : h.comp (inertiaImageProjection f) = (inertiaImageProjection f').comp α :=
    AddMonoidHom.ext fun m => Subtype.ext (hb m)
  refine ⟨h, hh, fun k hk => AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨m, rfl⟩ := inertiaImageProjection_surjective f x
  exact DFunLike.congr_fun (hk.trans hh.symm) m

section Arithmetic

variable (S : Subgroup I) [S.Normal]

private theorem stable_image (g : I) (x : inertiaImage (restrictInertiaMap f S)) :
    toCoinvariants τ S g x.val ∈ inertiaImage (restrictInertiaMap f S) := by
  obtain ⟨m, rfl⟩ := inertiaImageProjection_surjective (restrictInertiaMap f S) x
  change Coinvariants.mk (τ.comp S.subtype) (τ g (f m)) ∈ _
  rw [← show f (ρ g m) = τ g (f m) from DFunLike.congr_fun (f.isIntertwining' g) m]
  exact (inertiaImageProjection (restrictInertiaMap f S) (ρ g m)).property

/-- The ambient representation on the subgroup of target coinvariants. -/
private def ambientImageAction : Representation ℤ I (inertiaImage (restrictInertiaMap f S)) where
  toFun g := (((toCoinvariants τ S g).toAddMonoidHom.comp
    (inertiaImage (restrictInertiaMap f S)).subtype).codRestrict _ (stable_image f S g)).toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change toCoinvariants τ S 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change toCoinvariants τ S (g * h) x.val = toCoinvariants τ S g (toCoinvariants τ S h x.val)
    rw [map_mul]
    rfl

private theorem ambientImageAction_proj (g : I) (m : M) :
    ambientImageAction f S g (inertiaImageProjection (restrictInertiaMap f S) m) =
      inertiaImageProjection (restrictInertiaMap f S) (ρ g m) := by
  apply Subtype.ext
  change Coinvariants.mk (τ.comp S.subtype) (τ g (f m)) =
    Coinvariants.mk (τ.comp S.subtype) (f (ρ g m))
  rw [show f (ρ g m) = τ g (f m) from DFunLike.congr_fun (f.isIntertwining' g) m]

/-- The action on the image after taking coinvariants by a normal subgroup. -/
def inertiaImageAction : Representation ℤ (I ⧸ S) (inertiaImage (restrictInertiaMap f S)) :=
  QuotientGroup.lift S (ambientImageAction f S) (by
    intro g hg
    apply MonoidHom.mem_ker.mpr
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    obtain ⟨m, rfl⟩ := inertiaImageProjection_surjective (restrictInertiaMap f S) x
    exact Coinvariants.mk_self_apply (τ.comp S.subtype) ⟨g, hg⟩ (f m))

theorem inertiaImageAction_proj (g : I) (m : M) :
    inertiaImageAction f S (QuotientGroup.mk g) (inertiaImageProjection (restrictInertiaMap f S) m) =
      inertiaImageProjection (restrictInertiaMap f S) (ρ g m) :=
  ambientImageAction_proj f S g m

end Arithmetic

/-- The image projection and its dual are natural and equivariant. -/
theorem inertiaImageTransport : InertiaImageTransportStatement.{t,u,v} := by
  intro I _ M N _ _ ρ τ f R
  constructor
  · refine ⟨isClosedImmersion_restrictMap R _ (inertiaImageProjection_surjective f), ?_⟩
    intro J _ M' N' _ _ ρ' τ' f' δ α β hβ hsq q'
    obtain ⟨h, hh, hu⟩ := inertiaImage_map_exists f f' δ α β hβ hsq
    refine ⟨h, ⟨hh, ?_⟩, fun k hk => hu k hk.1⟩
    rw [restrictMap_comp, restrictMap_comp, hh]
  · intro S _ q
    refine ⟨inertiaImageAction f S, fun g => ⟨inertiaImageAction_proj f S g, ?_⟩, ?_⟩
    · rw [restrictMap_comp, restrictMap_comp]
      exact congrArg (restrictMap R) (AddMonoidHom.ext (inertiaImageAction_proj f S g))
    · intro ξ hξ
      apply MonoidHom.ext
      intro a
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      apply LinearMap.ext
      intro x
      obtain ⟨m, rfl⟩ := inertiaImageProjection_surjective (restrictInertiaMap f S) x
      exact ((hξ g).1 m).trans (inertiaImageAction_proj f S g m).symm

end Langlands.Ngo.Local
