import Langlands.Endoscopy.Weighted.CoverCenterExponent
import Langlands.Endoscopy.Weighted.CoverCentralProduct
import Langlands.GroupScheme.Reductive.ProductCenter
import Langlands.GroupScheme.Reductive.AlgebraicExtensionAscent
import Langlands.GroupScheme.BaseChangeReflection

/-! # An invertible exponent for the integral product kernel -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.GroupScheme.IntegralIsogeny

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

section Exponent

variable {S S' : Scheme.{u}} {A B G H Z : GroupScheme S} {n : ℕ}

/-- An exponent of the kernel on all test schemes. -/
def Killed (f : A ⟶ G) (n : ℕ) : Prop :=
  ∀ (U : Over S) (x : U ⟶ A.X), x ≫ f.hom.hom = 1 → x ^ n = 1

theorem Killed.of_precomp {f : A ⟶ G} (h : Killed f n) (e : B ≅ A) :
    Killed (e.hom ≫ f) n := by
  intro U x hx
  rw [Grp.comp_hom_hom, ← Category.assoc] at hx
  apply (isoPointsEquiv e U).injective
  rw [map_pow, map_one]
  exact h U _ hx

theorem Killed.of_postcomp {f : A ⟶ G} {g : G ⟶ H} (h : Killed (f ≫ g) n) :
    Killed f n := by
  intro U x hx
  apply h U x
  rw [Grp.comp_hom_hom, ← Category.assoc, hx, MonObj.one_comp]

/-- It suffices to test the exponent after a base change that detects equality
of maps on the kernel. -/
theorem Killed.descend (b : S' ⟶ S) {f : A ⟶ G} (h : Killed ((baseChange b).map f) n)
    (hinj : ∀ {x y : (kernel f).X ⟶ A.X}, (Over.pullback b).map x =
      (Over.pullback b).map y → x = y) : Killed f n := by
  have hι : (kernelι f).hom.hom ^ n = 1 := by
    apply hinj
    let φ : ((kernel f).X ⟶ A.X) →*
        ((Over.pullback b).obj (kernel f).X ⟶ ((baseChange b).obj A).X) :=
      (Over.pullback b).homMonoidHom
    change φ (_ ^ n) = φ 1
    rw [map_pow, map_one]
    apply h _ _
    have hcomp : (kernelι f).hom.hom ≫ f.hom.hom = 1 :=
      (mem_range_kernelι_iff f _).mp ⟨𝟙 _, Category.id_comp (kernelι f).hom.hom⟩
    change (Over.pullback b).map (kernelι f).hom.hom ≫ (Over.pullback b).map f.hom.hom =
      (1 : (Over.pullback b).obj (kernel f).X ⟶ ((baseChange b).obj G).X)
    rw [← Functor.map_comp, hcomp]
    exact (Over.pullback b).map_one (X := (kernel f).X) (M := G.X)
  intro U x hx
  obtain ⟨y, rfl⟩ := (mem_range_kernelι_iff f x).mpr hx
  change (y ≫ (kernelι f).hom.hom) ^ n = 1
  rw [← MonObj.comp_pow, hι, MonObj.comp_one]

/-- Projection to the second factor embeds the product kernel in its centre. -/
theorem killed_of_center {z : Z ⟶ G} {i : H ⟶ G} (hz : IsCentral z)
    (hzc : IsClosedSubgroup z) (h : IsCentralIsogeny (prodHom z i (hz.commute_values _)))
    (hc : ∀ (U : Over S) (x : U ⟶ H.X), x ∈ (center H).carrier U → x ^ n = 1) :
    Killed (prodHom z i (hz.commute_values _)) n := by
  have := hzc.mono_overHom
  intro U x hx
  let e := productPointsEquiv Z H U
  have hb : (e x).2 ^ n = 1 := hc _ _ ((mem_center_tensor_iff x).mp
    (h.mem_center_of_comp_eq_one hx)).2
  rw [comp_prodHom] at hx
  apply e.injective
  rw [map_pow, map_one]
  refine Prod.ext ?_ hb
  change (e x).1 ^ n = 1
  apply (cancel_mono z.hom.hom).mp
  change ((e x).1 ≫ z.hom.hom) * ((e x).2 ≫ i.hom.hom) = 1 at hx
  rw [MonObj.pow_comp, MonObj.one_comp, eq_inv_of_mul_eq_one_left hx, inv_pow,
    ← MonObj.pow_comp, hb, MonObj.one_comp, inv_one]

end Exponent

variable {F : Type u} [Field F] {G H Z : GroupScheme (Spec (CommRingCat.of F))}
    {z : Z ⟶ G} {i : H ⟶ G}

/-- Apply the split centre calculation over the algebraic closure and descend
an equality on the universal point of the generic kernel. -/
theorem generic_killed [IsAffineHom H.X.hom] (hH : IsSemisimple H)
    (hz : IsCentral z) (hzc : IsClosedSubgroup z)
    (h : IsCentralIsogeny (prodHom z i (hz.commute_values _)))
    {p : ℕ} (hp : p.Prime) (hd : Lie.dimension H < p) :
    ∃ n : ℕ, ¬ p ∣ n ∧ Killed (prodHom z i (hz.commute_values _)) n := by
  let K := AlgebraicClosure F
  let b := algebraBaseMap (CommRingCat.of F) K
  obtain ⟨hs, hf, hq⟩ := fieldExtension_fpqc F K
  have : Surjective b := hs
  have : Flat b := hf
  have : QuasiCompact b := hq
  have := hH.isConnectedReductive.smooth
  have hK : IsSemisimple ((baseChange b).obj H) := hH.baseChange_of_algebraicExtension
  have := hK.isConnectedReductive.isAffineHom
  have hdim : Lie.dimension ((baseChange b).obj H) = Lie.dimension H :=
    TorusExistence.finrank_lieKernel_baseChange H K
  obtain ⟨n, hn, he⟩ := center_exponent hK hp (hdim.trans_lt hd)
  refine ⟨n, hn, Killed.descend b ?_ (fun hxy => (Over.pullback b).map_injective hxy)⟩
  have hz' := hz.baseChange b
  rw [baseChange_prodHom _ _ _ _ (hz'.commute_values _)]
  apply Killed.of_precomp
  exact killed_of_center hz' (hzc.baseChange b)
    ((isCentralIsogeny_baseChange_prodHom_iff b _ _ _ _).mp (h.baseChange b)) he

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
    {O : LocalFieldIntegralModel F Z}

set_option linter.unusedSectionVars false in
/-- Flatness of the integral kernel propagates the generic exponent. -/
theorem integral_killed {n : ℕ} (hz : IsCentral z)
    (h : Killed (prodHom z i (hz.commute_values _)) n)
    (iz : O.Hom M z) (ih : N.Hom M i) (hiz : IsCentral iz.hom)
    (hf : IsIsogeny (prodHom iz.hom ih.hom (hiz.commute_values _))) :
    Killed (prodHom iz.hom ih.hom (hiz.commute_values _)) n := by
  let b := Spec.algebraMap (↥𝒪[F]) F
  let f := prodHom iz.hom ih.hom (hiz.commute_values _)
  have : Flat (kernel f).X.hom := MorphismProperty.of_isPullback (kernel_isPullback_scheme f)
    hf.2.1
  have := O.affine
  have := N.affine
  have : IsAffineHom (O.group ⊗ N.group).X.hom := by
    change IsAffineHom (O.group.X ⊗ N.group.X).hom
    rw [Over.tensorObj_hom]
    have : IsAffineHom (Limits.pullback.fst O.group.X.hom N.group.X.hom) :=
      MorphismProperty.pullback_fst _ _ N.affine
    infer_instance
  refine Killed.descend b ?_ (fun hxy => Langlands.AbelianScheme.genericFibre_map_injective F hxy)
  have hz' := hiz.baseChange b
  rw [baseChange_prodHom _ _ _ _ (hz'.commute_values _)]
  apply Killed.of_precomp
  apply Killed.of_postcomp (g := M.genericIso.hom)
  rw [prodHom_comp _ _ _ _ ((hz'.comp_iso M.genericIso).commute_values _)]
  have h' := h.of_precomp (tensorIso O.genericIso N.genericIso)
  change Killed ((O.genericIso.hom ⊗ₘ N.genericIso.hom) ≫ prodHom z i _) n at h'
  rw [tensorHom_prodHom _ _ _ _ (hz.commute_values _)
    ((hz.comp O.genericIso.hom).commute_values _)] at h'
  rw [prodHom_congr iz.generic_comm ih.generic_comm _ ((hz.comp O.genericIso.hom).commute_values _)]
  exact h'

end Langlands.GroupScheme.IntegralIsogeny
