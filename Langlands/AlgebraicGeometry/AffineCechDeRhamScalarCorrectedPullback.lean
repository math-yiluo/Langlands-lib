import Langlands.AlgebraicGeometry.AffineCechDeRhamReductionNaturality

/-! # Scalar compatibility of the corrected Čech pullback -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

namespace RelativeForms

variable {R T A B A' B' : Type u}
  [CommRing R] [CommRing T] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
  [Algebra R T] [Algebra R A] [Algebra R B] [Algebra T A'] [Algebra T B']
  {I : Ideal R} {J : Ideal T} (hI : I * I = ⊥) (hJ : J * J = ⊥)
  (a b : A →ₐ[R] B) (a' b' : A' →ₐ[T] B')
  (hab : ∀ x, a x - b x ∈ I.map (algebraMap R B))
  (hab' : ∀ x, a' x - b' x ∈ J.map (algebraMap T B'))
  (u : A →+* A') (v : B →+* B')
  (hu : ∀ r : R, u (algebraMap R A r) = algebraMap T A' (algebraMap R T r))

/-- Contraction against the difference of two congruent maps commutes with
scalar change when the two squares of section maps commute. -/
theorem contractDifferenceOne_across
    (h₁ : a'.toRingHom.comp u = v.comp a.toRingHom)
    (h₂ : b'.toRingHom.comp u = v.comp b.toRingHom) (ω : Ω[A⁄R]) :
    contractDifferenceOne a' b' hJ hab' (mapOneAcross u hu ω) =
      v (contractDifferenceOne a b hI hab ω) := by
  obtain ⟨z, rfl⟩ := KaehlerDifferential.tensorProductTo_surjective R A ω
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    rw [Derivation.tensorProductTo_tmul, (mapOneAcross u hu).map_smulₛₗ, mapOneAcross_d,
      contractDifferenceOne_smul_d, contractDifferenceOne_smul_d, map_mul, map_sub]
    have he (z : A) : a' (u z) = v (a z) := DFunLike.congr_fun h₁ z
    have hf (z : A) : b' (u z) = v (b z) := DFunLike.congr_fun h₂ z
    rw [he, he, hf]
  | add x y hx hy => simp only [map_add, hx, hy]

end RelativeForms

open RelativeForms

namespace LocalPullbacks

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  {I : Ideal R} {J : Ideal T} {β : U.I₀ → V.I₀}
  (L : LocalPullbacks (f := f) (g := g) (U := U) (V := V) I β)
  (M : LocalPullbacks (f := scalarStructure f T) (g := scalarStructure g T)
    (U := scalarAffineCover f T U) (V := scalarAffineCover g T V) J β)

/-- The pullbacks on each overlap commute with the scalar maps on section rings. -/
def ScalarCompatible : Prop :=
  ∀ {p : ℕ} (τ : Fin (p + 1) → U.I₀) (i : Fin (p + 1)),
    (M.sections τ i).toRingHom.comp (scalarTupleMap g T V (β ∘ τ)) =
      (scalarTupleMap f T U τ).comp (L.sections τ i).toRingHom

variable (hI : I * I = ⊥) (hJ : J * J = ⊥)

private theorem scalarTotalOne_cochainOne (h : L.ScalarCompatible M) (z : C1 g V) :
    scalarTotalOne f T U (L.cochainOne hI z) = M.cochainOne hJ (scalarTotalOne g T V z) := by
  apply Prod.ext
  · funext τ
    rw [show (scalarTotalOne f T U (L.cochainOne hI z)).1 =
      scalarPullFunctions f T U 1 (L.cochainOne hI z).1 from rfl,
      scalarPullFunctions_apply, LocalPullbacks.cochainOne_fst, map_add, LocalPullbacks.cochainOne_fst]
    have hr := mapOneAcross_natural _ (scalarTupleMap_commutes g T V ((β ∘ τ) ∘ vertex 1)) _
      (scalarTupleMap_commutes g T V (β ∘ τ)) (restrictSections g V (β ∘ τ) (vertex 1))
      (restrictSections (scalarStructure g T) (scalarAffineCover g T V) (β ∘ τ) (vertex 1))
      (scalarTupleMap_restrict g T V (β ∘ τ) (vertex 1)) (z.2 ((β ∘ τ) ∘ vertex 1))
    have hc := contractDifferenceOne_across hI hJ (L.sections τ 1) (L.sections τ 0)
      (M.sections τ 1) (M.sections τ 0) (L.congruent τ 1 0) (M.congruent τ 1 0)
      (scalarTupleMap g T V (β ∘ τ)) (scalarTupleMap f T U τ)
      (scalarTupleMap_commutes g T V (β ∘ τ)) (h τ 1) (h τ 0)
      (restrictCochain (oneForms g) z.2 (β ∘ τ) (vertex 1))
    change scalarTupleMap f T U τ (L.sections τ 0 (z.1 (β ∘ τ))) + _ =
      M.sections τ 0 (scalarTupleMap g T V (β ∘ τ) (z.1 (β ∘ τ))) + _
    exact congrArg₂ (· + ·) (DFunLike.congr_fun (h τ 0) _).symm
      (hc.symm.trans (congrArg (M.contraction hJ τ 1 0) hr.symm))
  · funext τ
    change mapOneAcross (scalarTupleMap f T U τ) (scalarTupleMap_commutes f T U τ)
      (mapOne (L.sections τ 0) (z.2 (β ∘ τ))) =
      mapOne (M.sections τ 0) (mapOneAcross (scalarTupleMap g T V (β ∘ τ))
        (scalarTupleMap_commutes g T V (β ∘ τ)) (z.2 (β ∘ τ)))
    exact (mapOneAcross_natural _ (scalarTupleMap_commutes g T V (β ∘ τ)) _
      (scalarTupleMap_commutes f T U τ) (L.sections τ 0) (M.sections τ 0) (h τ 0) _).symm

variable [Smooth f] [Smooth g] [IsSeparated f] [IsSeparated g] [Finite U.I₀] [Finite V.I₀]

/-- Scalar-compatible choices of local lifts give commuting scalar comparisons
on corrected degree-one pullback. -/
theorem scalarPullbackH1_pullbackH1 (h : L.ScalarCompatible M) (z : H1 g V) :
    scalarPullbackH1 f T U (L.pullbackH1 hI z) = M.pullbackH1 hJ (scalarPullbackH1 g T V z) := by
  obtain ⟨z, rfl⟩ := (boundaries g V).mkQ_surjective z
  rw [LocalPullbacks.pullbackH1_mk, scalarPullbackH1_class, scalarPullbackH1_class,
    LocalPullbacks.pullbackH1_mk]
  apply congrArg ((boundaries (scalarStructure f T) (scalarAffineCover f T U)).mkQ)
  exact Subtype.ext (scalarTotalOne_cochainOne L M hI hJ h z.val)

end LocalPullbacks

end Langlands.AlgebraicGeometry.AffineCechDeRham
