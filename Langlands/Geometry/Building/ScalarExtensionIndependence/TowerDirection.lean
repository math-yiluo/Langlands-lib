import Langlands.Geometry.Building.ScalarExtensionIndependence.TransportCharts

/-! # Scalar extension directions along a tower of four fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

variable (k ℓ K L : Type u) [Field k] [Field ℓ] [Field K] [Field L]
  [Algebra k ℓ] [Algebra k K] [Algebra k L] [Algebra ℓ K] [Algebra ℓ L] [Algebra K L]
  [IsScalarTower k ℓ K] [IsScalarTower k ℓ L] [IsScalarTower k K L] [IsScalarTower ℓ K L]
  (T : CommGroupScheme (Spec (CommRingCat.of k)))

/-- The tower comparisons cancel on base changes from `ℓ` to `L` of cocharacters of `T_ℓ`. -/
theorem baseChange_baseChange_torusTowerIso_inv (m : cocharacterLattice
    ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)) :
    cocharacterLattice.baseChange (algebraBaseMap K L) _
        (cocharacterLattice.baseChange (algebraBaseMap ℓ K) _ m ≫ (torusTowerIso k ℓ K T).inv) ≫
      (torusTowerIso k K L T).inv ≫ (torusTowerIso k ℓ L T).hom =
    cocharacterLattice.baseChange (algebraBaseMap ℓ L) _ m := by
  have hcoh := torusTowerIso_coherence k ℓ K L T
  have hT := cocharacterLattice.baseChange_comp_torusTowerIso ℓ K L
    ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T) m
  have hcancel : (torusTowerIso ℓ K L ((CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)).hom ≫
      (CommGroupScheme.baseChange (algebraBaseMap K L)).map (torusTowerIso k ℓ K T).inv ≫
        (torusTowerIso k K L T).inv ≫ (torusTowerIso k ℓ L T).hom = 𝟙 _ := by
    rw [← cancel_epi (torusTowerIso k ℓ L T).hom, reassoc_of% hcoh, Category.comp_id,
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Iso.hom_inv_id_assoc]
  rw [cocharacterLattice.baseChange_comp, ← hT, Category.assoc, Category.assoc, hcancel,
    Category.comp_id]

/-- **Directions along a tower.** For `k ⊆ ℓ ⊆ K ⊆ L` and `s : S → T_ℓ`, the scalar extension
direction from `ℓ` to `K`, carried to `T_K`, followed by the scalar extension direction from `K`
to `L` and carried to `(T_ℓ)_L`, is the scalar extension direction from `ℓ` to `L`. -/
theorem scalarExtensionDirection_tower {S : CommGroupScheme (Spec (CommRingCat.of ℓ))}
    (s : S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T) (w : V S) :
    cocharacterRealCongr (torusTowerIso k ℓ L T)
        ((cocharacterRealCongr (torusTowerIso k K L T)).symm
          (scalarExtensionDirection L (𝟙 ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
            ((cocharacterRealCongr (torusTowerIso k ℓ K T)).symm
              (scalarExtensionDirection K s w)))) =
      scalarExtensionDirection L s w := by
  induction w using TensorProduct.inductionOn with
  | tmul r ν =>
    rw [scalarExtensionDirection_tmul, cocharacterRealCongr_symm_tmul,
      scalarExtensionDirection_tmul, Category.comp_id, cocharacterRealCongr_symm_tmul,
      cocharacterRealCongr_tmul, Category.assoc, baseChange_baseChange_torusTowerIso_inv,
      scalarExtensionDirection_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **Directions along a tower with ramification factors.** The identity
`scalarExtensionDirection_tower` with the scalar factors `e₁` and `e₂` of the two steps, for an
identity map `s'` of `T_K`, gives the factor `e₃ = e₁ e₂` of the whole tower. -/
theorem scalarExtensionDirection_tower_smul {S : CommGroupScheme (Spec (CommRingCat.of ℓ))}
    (s : S ⟶ (CommGroupScheme.baseChange (algebraBaseMap k ℓ)).obj T)
    (s' : (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T ⟶
      (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T) (hs' : s' = 𝟙 _)
    (e₁ e₂ e₃ : ℕ) (he : e₁ * e₂ = e₃) (w : V S) :
    cocharacterRealCongr (torusTowerIso k ℓ L T)
        ((cocharacterRealCongr (torusTowerIso k K L T)).symm
          ((e₂ : ℝ) • scalarExtensionDirection L s'
            ((cocharacterRealCongr (torusTowerIso k ℓ K T)).symm
              ((e₁ : ℝ) • scalarExtensionDirection K s w)))) =
      (e₃ : ℝ) • scalarExtensionDirection L s w := by
  subst hs' he
  simp only [map_smul, smul_smul, scalarExtensionDirection_tower]
  rw [Nat.cast_mul, mul_comm]

end Langlands.Geometry.Building

namespace Langlands.Geometry.Building.KPApartmentData

variable {k : Type u} [Field k]
  {S S' : CommGroupScheme (Spec (CommRingCat.of k))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {i : S.toGrp ⟶ G} {j : S'.toGrp ⟶ H} [Mono i.hom.hom.left] [Mono j.hom.hom.left]
  {ω : kˣ → ℝ} (D : KPApartmentData i ω) (e : S ≅ S') (f : G ≅ H)
  (h : i ≫ f.hom = CommGroupScheme.groupHom e.hom ≫ j)

/-- The apartment transport on translates by real cocharacter representatives. -/
theorem apartmentTransportEquiv_mk_vadd (v : V S) (x : D.Apartment) :
    D.apartmentTransportEquiv e f h ((rootAnnihilator i).mkQ v +ᵥ x) =
      (rootAnnihilator j).mkQ (cocharacterRealCongr e v) +ᵥ D.apartmentTransportEquiv e f h x := by
  rw [apartmentTransportEquiv_vadd, Submodule.mkQ_apply, Submodule.mkQ_apply,
    translationSpaceTransportEquiv_mk]

end Langlands.Geometry.Building.KPApartmentData
