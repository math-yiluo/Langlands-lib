import Langlands.Stabilization.Ordinary.Local.IdeleNormComparison
import Langlands.Cohomology.Tate.FreeTensorCupProof

/-! # Local comparison by Tate–Nakayama and the idèle sequence -/

open CategoryTheory Langlands.Tate Langlands.ClassFieldTheory.Global
open scoped MonoidalCategory

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u

namespace IdeleNormComparison

variable {G : Type u} [Group G] [Fintype G]

private theorem cup_eq {A C : Rep.{u} IntegralScalar.{u} G}
    (D : Rep.{u} IntegralScalar.{u} G) [Module.Free IntegralScalar.{u} D]
    (a : groupCohomology A 2) (ha : IsTateClass A a) (f g : A ⟶ C)
    (h : (groupCohomology.functor _ _ 2).map f a = (groupCohomology.functor _ _ 2).map g a)
    (x : tateCohomology (A ⊗ D) 0) :
    (tateCohomologyFunctor 0).map (f ⊗ₘ 𝟙 D) x =
    (tateCohomologyFunctor 0).map (g ⊗ₘ 𝟙 D) x := by
  let e := TateCohomology.isoGroupCohomology (R := IntegralScalar.{u}) (G := G) 2
  have ha' : (tateCohomologyFunctor 2).map f ((e.app A).inv a) =
      (tateCohomologyFunctor 2).map g ((e.app A).inv a) := by
    calc
      _ = (e.app C).inv ((groupCohomology.functor _ _ 2).map f a) :=
        ConcreteCategory.congr_hom (e.inv.naturality f).symm a
      _ = (e.app C).inv ((groupCohomology.functor _ _ 2).map g a) := by rw [h]
      _ = _ := ConcreteCategory.congr_hom (e.inv.naturality g) a
  suffices ∀ z : tateCohomology (A ⊗ D) (2 + -2),
      (tateCohomologyFunctor (2 + -2)).map (f ⊗ₘ 𝟙 D) z =
      (tateCohomologyFunctor (2 + -2)).map (g ⊗ₘ 𝟙 D) z by
    rw [add_neg_cancel] at this
    exact this x
  intro z
  obtain ⟨b, hb⟩ := (freeTensorCup G A D a ha (-2)).surjective z
  subst z
  exact (tensorCup_naturality 2 (-2) f (𝟙 D) ((e.app A).inv a) b).trans
    ((congrArg (fun c => tensorCup C D 2 (-2) c ((tateCohomologyFunctor (-2)).map (𝟙 D) b)) ha').trans
      (tensorCup_naturality 2 (-2) g (𝟙 D) ((e.app A).inv a) b).symm)

variable {R : Type u} [CommRing R]

private theorem lift_norm (S : ShortComplex (Rep.{u} R G)) (hs : S.ShortExact)
    (x : S.X₂.ρ.invariants)
    (h : zeroClass S.X₃ ((Rep.invariantsFunctor R G).map S.g x) = 0) :
    ∃ (z : S.X₁.ρ.invariants) (y : S.X₂), x.val = S.f.hom z.val + S.X₂.ρ.norm y := by
  obtain ⟨t, ht⟩ := (zeroClass_eq_zero_iff _).mp h
  obtain ⟨y, hy⟩ := (Rep.epi_iff_surjective S.g).mp hs.epi_g t
  have hn : S.g.hom (S.X₂.ρ.norm y) = S.g.hom x.val := by
    calc
      _ = S.X₃.ρ.norm (S.g.hom y) := by
        exact congrArg (fun k : S.X₂ ⟶ S.X₃ => k.hom y) (Rep.norm_comm S.g).symm
      _ = S.X₃.ρ.norm t := by rw [hy]
      _ = _ := congrArg Subtype.val ht
  have hex : LinearMap.range S.f.hom.toLinearMap = LinearMap.ker S.g.hom.toLinearMap :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((S.exact_map_iff_of_faithful (forget₂ _ (ModuleCat R))).mpr hs.exact)
  have hm : x.val - S.X₂.ρ.norm y ∈ LinearMap.range S.f.hom.toLinearMap := by
    rw [hex, LinearMap.mem_ker]
    exact (map_sub S.g.hom _ _).trans (sub_eq_zero.mpr hn.symm)
  obtain ⟨z, hz⟩ := hm
  change S.f.hom z = x.val - S.X₂.ρ.norm y at hz
  refine ⟨⟨z, ?_⟩, y, (sub_eq_iff_eq_add.mp hz.symm)⟩
  intro σ
  apply (Rep.mono_iff_injective _).mp hs.mono_f
  rw [Rep.hom_comm_apply, hz, map_sub, x.property σ, S.X₂.ρ.self_norm_apply]

private theorem compare {A : Rep.{u} IntegralScalar.{u} G}
    (D : Rep.{u} IntegralScalar.{u} G) [Module.Free IntegralScalar.{u} D]
    (a : groupCohomology A 2) (ha : IsTateClass A a)
    (S : ShortComplex (Rep.{u} IntegralScalar.{u} G)) (hs : S.ShortExact)
    (f g : A ⟶ S.X₂)
    (h : (groupCohomology.functor _ _ 2).map (f ≫ S.g) a =
      (groupCohomology.functor _ _ 2).map (g ≫ S.g) a) (x : (A ⊗ D).ρ.invariants) :
    ∃ (z : (S.X₁ ⊗ D).ρ.invariants) (y : (S.X₂ ⊗ D).V),
      (f ⊗ₘ 𝟙 D).hom x.val - (g ⊗ₘ 𝟙 D).hom x.val =
        (S.f ⊗ₘ 𝟙 D).hom z.val + (S.X₂ ⊗ D).ρ.norm y := by
  have flat : @Module.Flat IntegralScalar.{u} D _ _ D.hV2 := by
    have hm := FreeTensor.integralModule_eq (ULift.module : Module IntegralScalar.{u} D) D.hV2
    exact hm ▸ (Module.Flat.of_free : Module.Flat IntegralScalar.{u} D)
  let H := Rep.invariantsFunctor IntegralScalar.{u} G
  let u := H.map (f ⊗ₘ 𝟙 D) x - H.map (g ⊗ₘ 𝟙 D) x
  have hz : zeroClass (S.X₃ ⊗ D) (H.map (S.g ⊗ₘ 𝟙 D) u) = 0 := by
    have hh := cup_eq D a ha (f ≫ S.g) (g ≫ S.g) h (zeroClass (A ⊗ D) x)
    rw [zeroClass_naturality, zeroClass_naturality] at hh
    dsimp only [u, H]
    rw [map_sub, map_sub, sub_eq_zero, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
      MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp]
    exact hh
  rw [MonoidalCategory.tensorHom_id S.f]
  rw [MonoidalCategory.tensorHom_id S.g] at hz
  exact lift_norm _ (FreeTensor.flat_tensorRight_shortExact S hs D) u hz

end IdeleNormComparison

/-- Two local maps inducing the same class differ by a principal tensor and a norm. -/
theorem ideleNormComparison : IdeleNormComparisonStatement.{u} := by
  intro F E _ _ _ _ _ _ _ A D _ a ha f g h x
  exact IdeleNormComparison.compare D a ha _ (ideleCoefficientSequence_shortExact F E) f g h x

end Langlands.Stabilization.Ordinary.Local
