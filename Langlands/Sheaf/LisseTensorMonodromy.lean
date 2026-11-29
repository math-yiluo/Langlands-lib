import Langlands.MathlibBase
import Langlands.Sheaf.LisseTensorStalk
import Langlands.Sheaf.LisseStalkDetection

/-!
# Monodromy of tensor products of lisse sheaves

The stalk of the tensor product of two lisse sheaves at a geometric point is the tensor product
of the stalks, compatibly with the monodromy; a lisse sheaf whose monodromy representation is the
tensor product of those of two lisse sheaves is isomorphic to their tensor product.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale

variable {l : ℕ} [Fact l.Prime] {Y : Scheme.{u}} {Ω : Type u} [Field Ω]

/-- The tensor product `G ⊗_{ℚ̄_ℓ} H` of two lisse sheaves, as a lisse sheaf. -/
abbrev lisseTensor (G H : LisseSheaf l Y) : LisseSheaf l Y :=
  ⟨(Mod.tensorLeft H.obj).obj G.obj, IsAdicLisseSheaf.tensorLeft G.property H.property⟩

variable (t : Spec (.of (AlgebraicClosure Ω)) ⟶ Y)

/-- The `ℚ̄_ℓ`-linear comparison `G_t ⊗ H_t → (G ⊗ H)_t` of stalks at a geometric point. -/
def lisseTensorStalkMap (G H : LisseSheaf l Y) :
    TensorProduct (PadicAlgCl l) (LisseMonodromy.StalkSpace t G) (LisseMonodromy.StalkSpace t H)
      →ₗ[PadicAlgCl l] LisseMonodromy.StalkSpace t (lisseTensor G H) :=
  ((WeilCoefficients.toModuleCat l).map (tensorStalkMap t G.obj H.obj)).hom ∘ₗ
    WeilCoefficients.tensorRestrict ((lisseStalk l t).obj G) ((lisseStalk l t).obj H)

lemma lisseTensorStalkMap_tmul (G H : LisseSheaf l Y) (g : LisseMonodromy.StalkSpace t G)
    (h : LisseMonodromy.StalkSpace t H) :
    lisseTensorStalkMap t G H (g ⊗ₜ h) =
      (tensorStalkMap t G.obj H.obj).hom
        (WeilCoefficients.ofToModuleCat g ⊗ₜ WeilCoefficients.ofToModuleCat h) :=
  congrArg ((WeilCoefficients.toModuleCat l).map (tensorStalkMap t G.obj H.obj)).hom
    (WeilCoefficients.tensorRestrict_tmul _ _ g h)

/-- At a geometric point the comparison of stalks is bijective
(`AlgebraicGeometry.ProEtale.isIso_tensorStalkMap`). -/
lemma lisseTensorStalkMap_bijective (G H : LisseSheaf l Y) :
    Function.Bijective (lisseTensorStalkMap t G H) := by
  have : IsIso (tensorStalkMap t G.obj H.obj) := isIso_tensorStalkMap _ _ H.property
  exact (ConcreteCategory.bijective_of_isIso ((WeilCoefficients.toModuleCat l).map
    (tensorStalkMap t G.obj H.obj))).comp (WeilCoefficients.tensorRestrict_bijective _ _)

/-- The identification of the tensor product of the stalks of two lisse sheaves with the stalk of
their tensor product. -/
def lisseTensorStalkEquiv (G H : LisseSheaf l Y) :
    TensorProduct (PadicAlgCl l) (LisseMonodromy.StalkSpace t G) (LisseMonodromy.StalkSpace t H)
      ≃ₗ[PadicAlgCl l] LisseMonodromy.StalkSpace t (lisseTensor G H) :=
  LinearEquiv.ofBijective _ (lisseTensorStalkMap_bijective t G H)

/-- The comparison of stalks intertwines the monodromy of `G ⊗ H` with the tensor product of the
monodromies of `G` and `H` (`AlgebraicGeometry.ProEtale.LisseMonodromy.mono_tensorStalkMap`). -/
lemma lisseTensorStalkMap_rep (M : LisseMonodromy l Y Ω) (G H : LisseSheaf l Y)
    (g : Aut (Scheme.FiniteEtale.fiber t))
    (x : TensorProduct (PadicAlgCl l) (LisseMonodromy.StalkSpace t G)
      (LisseMonodromy.StalkSpace t H)) :
    M.rep t (lisseTensor G H) g (lisseTensorStalkMap t G H x) =
      lisseTensorStalkMap t G H (((M.rep t G).tprod (M.rep t H)) g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, lisseTensorStalkMap_tmul,
      lisseTensorStalkMap_tmul]
    exact M.mono_tensorStalkMap _ G H (IsAdicLisseSheaf.tensorLeft G.property H.property) _ _
  | add x y hx hy => simp only [map_add, hx, hy]

variable {t}

/-- **Tensor products.** If the monodromy at `t` is an equivalence, a lisse sheaf `T` whose stalk is
identified with `A ⊗ B`, compatibly with the monodromy and `ρA ⊗ ρB`, is isomorphic to `G ⊗ H` for
lisse sheaves `G` and `H` whose stalks are identified with `A` and `B` compatibly with the
monodromy and `ρA` and `ρB`. -/
theorem LisseMonodromy.IsEquivalenceAt.nonempty_iso_lisseTensor {M : LisseMonodromy l Y Ω}
    (hM : M.IsEquivalenceAt t) {G H T : LisseSheaf l Y} {A B : Type*} [AddCommGroup A]
    [Module (PadicAlgCl l) A] [AddCommGroup B] [Module (PadicAlgCl l) B]
    (ρA : Representation (PadicAlgCl l) (Aut (Scheme.FiniteEtale.fiber t)) A)
    (ρB : Representation (PadicAlgCl l) (Aut (Scheme.FiniteEtale.fiber t)) B)
    (θG : LisseMonodromy.StalkSpace t G ≃ₗ[PadicAlgCl l] A)
    (hG : ∀ g v, θG (M.rep t G g v) = ρA g (θG v))
    (θH : LisseMonodromy.StalkSpace t H ≃ₗ[PadicAlgCl l] B)
    (hH : ∀ g v, θH (M.rep t H g v) = ρB g (θH v))
    (θT : LisseMonodromy.StalkSpace t T ≃ₗ[PadicAlgCl l] TensorProduct (PadicAlgCl l) A B)
    (hT : ∀ g v, θT (M.rep t T g v) = (ρA.tprod ρB) g (θT v)) :
    Nonempty (T ≅ lisseTensor G H) := by
  have hGs : ∀ g a, θG.symm (ρA g a) = M.rep t G g (θG.symm a) := fun g a => by
    rw [LinearEquiv.symm_apply_eq, hG, LinearEquiv.apply_symm_apply]
  have hHs : ∀ g b, θH.symm (ρB g b) = M.rep t H g (θH.symm b) := fun g b => by
    rw [LinearEquiv.symm_apply_eq, hH, LinearEquiv.apply_symm_apply]
  have hC : ∀ g x, (TensorProduct.congr θG θH).symm ((ρA.tprod ρB) g x) =
      ((M.rep t G).tprod (M.rep t H)) g ((TensorProduct.congr θG θH).symm x) := by
    intro g x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.congr_symm_tmul,
        TensorProduct.congr_symm_tmul, Representation.tprod_apply, TensorProduct.map_tmul, hGs,
        hHs]
    | add x y hx hy => simp only [map_add, hx, hy]
  refine hM.nonempty_iso_of_stalkEquiv
    (θT.trans ((TensorProduct.congr θG θH).symm.trans (lisseTensorStalkEquiv t G H)))
    fun g v => ?_
  simp only [LinearEquiv.trans_apply]
  rw [hT, hC]
  exact (lisseTensorStalkMap_rep t M G H g _).symm

end AlgebraicGeometry.ProEtale
