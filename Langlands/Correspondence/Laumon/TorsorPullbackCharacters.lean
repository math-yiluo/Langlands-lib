import Langlands.Correspondence.Laumon.ProPCoverComparison
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.TorsorPullback
import WeilConjectures.CategoryTheory.Sites.EtaleTorsorH1Functoriality
import WeilConjectures.AlgebraicGeometry.SchemeTorsorPullbackCompatible
import WeilConjectures.AlgebraicGeometry.EtaleTorsorUnitActionUnique

/-!
# Pullback of torsor classes and of monodromy characters

Let `f : X ⟶ Y` be a morphism of schemes with `X` connected and `M` a finite abelian group. The
pullback map `H¹(Y_ét, M) → H¹(X_ét, f^* M) ≅ H¹(X_ét, M)` sends the class of an `M`-torsor
`P ⟶ Y` to the class of its base change `P ×_Y X ⟶ X`. If `Y` is connected too and `x` is a
geometric point of `X`, then under the identifications `H¹(−, M) ≅ Hom_cont(π₁(−), M)` by
monodromy characters this pullback map is precomposition with
`pullbackPathHom f x : π₁(X, x) → π₁(Y, f ∘ x)`. In particular the pullback map on `H¹(−, ℤ/p)`
is bijective if and only if precomposition with `pullbackPathHom f x` is a bijection of
continuous `𝔽_p`-characters.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry PreGaloisCategory

namespace Langlands.Henniart.Laumon

section ClassH1

variable {M : Type (u + 1)} [AddCommGroup M] [Finite M] {X Y : Scheme.{u}} [ConnectedSpace X]
  (f : X ⟶ Y)

/-- **Pullback of torsor classes.** For a morphism `f : X ⟶ Y` with `X` connected and an
`M`-torsor `t` over `Y`, the pullback map `H¹(Y_ét, M) → H¹(X_ét, f^* M) ≅ H¹(X_ét, M)` (the
identification of `f^* M` with the constant sheaf `M` being
`Scheme.upperStarConstantSheafIso`) sends the class of `t` to the class of its base change
`t.pullback f`. -/
theorem etaleTorsor_classH1_pullback (t : Scheme.EtaleTorsor M Y) :
    Sheaf.H.map ((Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1} f).app
        (AddCommGrpCat.of M)).hom 1
      (Etale.cohomologyMap f _ 1 (Scheme.EtaleTorsor.classH1 M Y ⟦t⟧)) =
      Scheme.EtaleTorsor.classH1 M X ⟦t.pullback f⟧ := by
  let G := (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of M)
  let c := (Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1} f).app (AddCommGrpCat.of M)
  let T := t.toSheafTorsor
  let t₀ := t.pullback f
  obtain ⟨T', eT, hT, hcl⟩ := Sheaf.Torsor.etale_torsor_h1_functoriality.1 Y X f G T
  let R := Sheaf.Torsor.ofIso c.symm t₀.toSheafTorsor
  have hrepr : t₀.toSheafTorsor ≈ Sheaf.Torsor.ofIso c R :=
    Setoid.symm (Sheaf.Torsor.ofIso_symm_ofIso_equiv c.symm t₀.toSheafTorsor)
  obtain ⟨E, hE⟩ := Etale.scheme_torsor_pullback_compatible f M t t₀
    (Iso.refl _ : Limits.pullback t.π f ≅ t₀.P) (Category.id_comp _) (fun m => by
      erw [Iso.refl_hom, Category.comp_id]) R hrepr
  have hTR : T' ≈ R := ⟨⟨eT.symm ≪≫ E,
    Etale.etale_torsor_unit_action_unique f G T T' R eT E hT hE⟩⟩
  have hmap : Sheaf.Torsor.classH1 _ terminalIsTerminal ⟦Sheaf.Torsor.ofIso c R⟧ =
      Sheaf.H.map c.hom 1 (Sheaf.Torsor.classH1 _ terminalIsTerminal ⟦R⟧) :=
    Sheaf.Torsor.classH1_eq_map_of_equivariant terminalIsTerminal c.hom R
      (Sheaf.Torsor.ofIso c R) (fun _ x => x) (fun _ _ _ _ => rfl) (fun U a x => by
        change R.vadd U a x = R.vadd U (c.inv.hom.app U (c.hom.hom.app U a)) x
        congr 1
        change a = ((sheafSections _ AddCommGrpCat.{u + 1}).obj U).map (c.hom ≫ c.inv) a
        rw [c.hom_inv_id, CategoryTheory.Functor.map_id]
        rfl)
  rw [Scheme.EtaleTorsor.classH1_mk, Scheme.EtaleTorsor.classH1_mk, hcl, Quotient.sound hTR]
  exact hmap.symm.trans (congrArg _ (Quotient.sound (Setoid.symm hrepr)))

/-- The pullback map `constantZModPullback` on `H¹(−, ℤ/p)` sends the class of a
`ℤ/p`-torsor to the class of its base change. -/
theorem constantZModPullback_classH1 (p : ℕ) [Fact p.Prime]
    (t : Scheme.EtaleTorsor (ULift.{u + 1} (ZMod p)) Y) :
    constantZModPullback p f 1 (Scheme.EtaleTorsor.classH1 _ Y ⟦t⟧) =
      Scheme.EtaleTorsor.classH1 _ X ⟦t.pullback f⟧ :=
  etaleTorsor_classH1_pullback f t

end ClassH1

section Characters

/-- Precomposition with a continuous homomorphism `ψ : A → B` is bijective on continuous
`K`-characters if and only if it is so on `K'`-characters, for an isomorphism `K ≃ₜ* K'` of
topological groups. -/
theorem bijective_comp_iff_of_continuousMulEquiv {A B K K' : Type*} [Monoid A] [Monoid B]
    [Monoid K] [Monoid K'] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace K]
    [TopologicalSpace K'] (ψ : A →ₜ* B) (e : K ≃ₜ* K') :
    Function.Bijective (fun χ : B →ₜ* K => χ.comp ψ) ↔
      Function.Bijective (fun χ : B →ₜ* K' => χ.comp ψ) := by
  let eB : (B →ₜ* K) ≃ (B →ₜ* K') :=
    { toFun χ := (e : K →ₜ* K').comp χ
      invFun χ := (e.symm : K' →ₜ* K).comp χ
      left_inv χ := by ext b; simp
      right_inv χ := by ext b; simp }
  let eA : (A →ₜ* K) ≃ (A →ₜ* K') :=
    { toFun χ := (e : K →ₜ* K').comp χ
      invFun χ := (e.symm : K' →ₜ* K).comp χ
      left_inv χ := by ext b; simp
      right_inv χ := by ext b; simp }
  have h : (fun χ : B →ₜ* K' => χ.comp ψ) = eA ∘ (fun χ : B →ₜ* K => χ.comp ψ) ∘ eB.symm := by
    funext χ
    ext a
    simp [eA, eB]
  rw [h, eA.comp_bijective, eB.symm.bijective_comp]

universe u₁ u₂ w

variable {C : Type u₁} [Category.{u₂} C] [GaloisCategory C] (F : C ⥤ FintypeCat.{w})
  [FiberFunctor F] (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [∀ X, MulAction G (F.obj X)] [IsFundamentalGroup F G]

/-- `toAut F G` as a continuous homomorphism. -/
def toAutContinuousMonoidHom : G →ₜ* Aut F where
  toMonoidHom := toAut F G
  continuous_toFun := toAut_continuous F G

/-- For a fundamental group `G` of a fibre functor `F`, precomposition with `toAut F G` is a
bijection from the continuous characters of `Aut F` to those of `G`. -/
theorem bijective_comp_toAut {K : Type*} [Monoid K] [TopologicalSpace K] :
    Function.Bijective (fun χ : Aut F →ₜ* K => χ.comp (toAutContinuousMonoidHom F G)) := by
  have hb := toAut_bijective F G
  refine ⟨fun χ₁ χ₂ h => ContinuousMonoidHom.ext fun σ => ?_, fun φ => ?_⟩
  · obtain ⟨g, rfl⟩ := hb.2 σ
    exact DFunLike.congr_fun h g
  · have hc : Continuous (toAutMulEquiv F G).symm := by
      refine (toAutHomeo F G).symm.continuous.congr fun σ => hb.1 ?_
      change toAut F G ((toAutHomeo F G).symm σ) = toAut F G ((toAutMulEquiv F G).symm σ)
      rw [← toAutHomeo_apply, Homeomorph.apply_symm_apply, ← toAutMulEquiv_apply,
        MulEquiv.apply_symm_apply]
    refine ⟨φ.comp ⟨(toAutMulEquiv F G).symm.toMonoidHom, hc⟩, ContinuousMonoidHom.ext fun g => ?_⟩
    change φ ((toAutMulEquiv F G).symm (toAutMulEquiv F G g)) = φ g
    rw [MulEquiv.symm_apply_apply]

end Characters

section Monodromy

open Scheme.FiniteEtale

open scoped FintypeCatDiscrete

variable {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y] (f : X ⟶ Y)
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ X)

/-- `pullbackPathHom f x : π₁(X, x) → π₁(Y, f ∘ x)` as a continuous homomorphism. -/
def pullbackPathContinuousHom : Aut (fiber x) →ₜ* Aut (fiber (x ≫ f)) where
  toMonoidHom := pullbackPathHom f x
  continuous_toFun := continuous_pullbackPathHom f x

/-- On fundamental groups in the universe of the schemes, `pullbackPathHom f x` is the map
`fundamentalGroupMap` induced by the path `pullbackFiberIso f x`. -/
theorem toAut_fundamentalGroupMap (GX GY : Type u) [Group GX] [TopologicalSpace GX]
    [IsTopologicalGroup GX] [CompactSpace GX] [∀ P, MulAction GX ((fiber x).obj P)]
    [IsFundamentalGroup (fiber x) GX] [Group GY] [TopologicalSpace GY] [IsTopologicalGroup GY]
    [CompactSpace GY] [∀ P, MulAction GY ((fiber (x ≫ f)).obj P)]
    [IsFundamentalGroup (fiber (x ≫ f)) GY] (g : GX) :
    toAut (fiber (x ≫ f)) GY (fundamentalGroupMap (pullbackFiberIso f x) GX GY g) =
      pullbackPathHom f x (toAut (fiber x) GX g) := by
  let τ := pullbackFiberIso f x
  refine Aut.ext (Iso.ext (NatTrans.ext (funext fun P => FintypeCat.hom_ext _ _ fun z => ?_)))
  have h : (pullbackPathHom f x (toAut (fiber x) GX g)).asIso.hom.app P z =
      τ.hom.app P ((toAut (fiber x) GX g).asIso.hom.app _ (τ.inv.app P z)) := rfl
  rw [h, toAut_hom_app_apply, toAut_hom_app_apply]
  have hz : τ.hom.app P (τ.inv.app P z) = z := ConcreteCategory.congr_hom (τ.inv_hom_id_app P) z
  conv_lhs => rw [← hz]
  exact fundamentalGroupMap_smul τ GX GY g P _

variable (M : Type (u + 1)) [AddCommGroup M] [Finite M] [TopologicalSpace M] [DiscreteTopology M]

/-- **Pullback on `H¹` and characters of fundamental groups.** For a morphism `f : X ⟶ Y` of
connected schemes, a geometric point `x` of `X` and a finite abelian group `M`, the pullback
map `H¹(Y_ét, M) → H¹(X_ét, M)` is bijective if and only if precomposition with
`pullbackPathHom f x : π₁(X, x) → π₁(Y, f ∘ x)` is a bijection from the continuous
homomorphisms `π₁(Y, f ∘ x) → M` to the continuous homomorphisms `π₁(X, x) → M`. -/
theorem bijective_classH1_pullback_iff :
    Function.Bijective (Sheaf.H.map ((Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1}
        f).app (AddCommGrpCat.of M)).hom 1 ∘ Etale.cohomologyMap f
          ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of M)) 1) ↔
      Function.Bijective (fun χ : Aut (fiber (x ≫ f)) →ₜ* Multiplicative M =>
        χ.comp (pullbackPathContinuousHom f x)) := by
  obtain ⟨GX, _, _⟩ := exists_isFundamentalGroup x
  obtain ⟨GY, _, _⟩ := exists_isFundamentalGroup (x ≫ f)
  have : ∀ P, ContinuousSMul GX ((fiber x).obj P) := fun P => IsFundamentalGroup.continuous_smul P
  have : ∀ P, ContinuousSMul GY ((fiber (x ≫ f)).obj P) :=
    fun P => IsFundamentalGroup.continuous_smul P
  let ρ : GX →ₜ* GY :=
    { toMonoidHom := fundamentalGroupMap (pullbackFiberIso f x) GX GY
      continuous_toFun := continuous_fundamentalGroupMap (pullbackFiberIso f x) GX GY }
  let eX := Scheme.EtaleTorsor.sheafHEquivContinuousMonoidHom M x GX
  let eY := Scheme.EtaleTorsor.sheafHEquivContinuousMonoidHom M (x ≫ f) GY
  -- the square of the pullback map and precomposition with `ρ`
  have hsq : eX ∘ (Sheaf.H.map ((Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1}
        f).app (AddCommGrpCat.of M)).hom 1 ∘ Etale.cohomologyMap f
          ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of M)) 1) = (fun χ : GY →ₜ* Multiplicative M => χ.comp ρ) ∘ eY := by
    funext h
    obtain ⟨q, rfl⟩ := Scheme.EtaleTorsor.bijective_classH1.2 h
    induction q using Quotient.inductionOn with
    | h t =>
      refine ContinuousMonoidHom.ext fun g => ?_
      simp only [Function.comp_apply]
      rw [etaleTorsor_classH1_pullback, Scheme.EtaleTorsor.sheafHEquivContinuousMonoidHom_classH1,
        Scheme.EtaleTorsor.sheafHEquivContinuousMonoidHom_classH1]
      exact Scheme.EtaleTorsor.monodromy_pullback (f := f) (s := x) (t := t) (G := GX)
        (G' := GY) g
  have h₁ : Function.Bijective (Sheaf.H.map ((Scheme.upperStarConstantSheafIso
        AddCommGrpCat.{u + 1} f).app (AddCommGrpCat.of M)).hom 1 ∘ Etale.cohomologyMap f
          ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
            (AddCommGrpCat.of M)) 1) ↔
      Function.Bijective (fun χ : GY →ₜ* Multiplicative M => χ.comp ρ) := by
    rw [← eX.comp_bijective, hsq, eY.bijective_comp]
  -- the square of precomposition with `ρ` and with `pullbackPathHom f x`
  let aX := Equiv.ofBijective _ (bijective_comp_toAut (K := Multiplicative M) (fiber x) GX)
  let aY := Equiv.ofBijective _ (bijective_comp_toAut (K := Multiplicative M) (fiber (x ≫ f)) GY)
  have hsq' : aX ∘ (fun χ : Aut (fiber (x ≫ f)) →ₜ* Multiplicative M =>
      χ.comp (pullbackPathContinuousHom f x)) =
      (fun χ : GY →ₜ* Multiplicative M => χ.comp ρ) ∘ aY := by
    funext χ
    refine ContinuousMonoidHom.ext fun g => ?_
    change χ (pullbackPathHom f x (toAut (fiber x) GX g)) =
      χ (toAut (fiber (x ≫ f)) GY (fundamentalGroupMap (pullbackFiberIso f x) GX GY g))
    rw [toAut_fundamentalGroupMap]
  rw [h₁, ← aX.comp_bijective, hsq', aY.bijective_comp]

/-- **Pullback on `H¹(−, ℤ/p)` and `𝔽_p`-characters.** For a morphism `f : X ⟶ Y` of connected
schemes and a geometric point `x` of `X`, the pullback map
`constantZModPullback p f 1 : H¹(Y_ét, ℤ/p) → H¹(X_ét, ℤ/p)` is bijective if and only if
precomposition with `pullbackPathHom f x` is a bijection from the continuous homomorphisms
`π₁(Y, f ∘ x) → 𝔽_p` to the continuous homomorphisms `π₁(X, x) → 𝔽_p`. -/
theorem bijective_constantZModPullback_iff (p : ℕ) [Fact p.Prime] :
    Function.Bijective (constantZModPullback p f 1) ↔
      Function.Bijective (fun χ : Aut (fiber (x ≫ f)) →ₜ* Multiplicative (ZMod p) =>
        χ.comp (pullbackPathContinuousHom f x)) := by
  let e : Multiplicative (ULift.{u + 1} (ZMod p)) ≃ₜ* Multiplicative (ZMod p) :=
    { toMulEquiv := AddEquiv.toMultiplicative AddEquiv.ulift
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  rw [← bijective_comp_iff_of_continuousMulEquiv _ e]
  exact bijective_classH1_pullback_iff f x (ULift.{u + 1} (ZMod p))

end Monodromy

end Langlands.Henniart.Laumon
