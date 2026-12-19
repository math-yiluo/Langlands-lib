import Langlands.GroupScheme.Reductive.FibrewiseCentralIsogenyProof
import Langlands.GroupScheme.CentralIsogeny.FpqcReflection
import Langlands.GroupScheme.CentralIsogeny.Transport
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.Reductive.GeometricSimplyConnected
import Langlands.GroupScheme.BaseChangeReflection

/-! # Pointwise local criteria for central isogenies and simply connected fibres -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme

variable {S T S'' : Scheme.{u}} {G H : GroupScheme S}

/-- Iterated base change of a homomorphism agrees with base change along the composite,
up to the canonical comparisons. -/
private theorem baseChangeCompIso_naturality (a : T ⟶ S) (b : S'' ⟶ T) (f : G ⟶ H) :
    (baseChange (b ≫ a)).map f ≫ (baseChangeCompIso a b H).hom =
      (baseChangeCompIso a b G).hom ≫ (baseChange b).map ((baseChange a).map f) :=
  ((Functor.mapGrpNatIso (Over.pullbackComp b a)) ≪≫ Functor.mapGrpCompIso).hom.naturality f

/-- Being a central isogeny after base change along a composite is the same as being one
after the iterated base change. -/
theorem isCentralIsogeny_baseChange_comp_iff (a : T ⟶ S) (b : S'' ⟶ T) (f : G ⟶ H) :
    IsCentralIsogeny ((baseChange (b ≫ a)).map f) ↔
      IsCentralIsogeny ((baseChange b).map ((baseChange a).map f)) := by
  have hn := baseChangeCompIso_naturality a b f
  have h₁ : (baseChange (b ≫ a)).map f = (baseChangeCompIso a b G).hom ≫
      ((baseChange b).map ((baseChange a).map f) ≫ (baseChangeCompIso a b H).inv) := by
    rw [← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h₁, isCentralIsogeny_iso_comp_iff]
  constructor
  · intro h
    have h' := h.comp_iso (baseChangeCompIso a b H)
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using h'
  · intro h
    exact h.comp_iso (baseChangeCompIso a b H).symm

/-- If a homomorphism becomes a central isogeny after base change along `c : T ⟶ S`, then
its fibre over the residue field of every image point `c t` is a central isogeny. The proof
pulls the fibre back along the faithfully flat field extension `κ(c t) → κ(t)` and applies
fpqc reflection of central isogenies. -/
theorem IsCentralIsogeny.residueFiber_of_baseChange (c : T ⟶ S) (t : T) {f : G ⟶ H}
    (hf : IsCentralIsogeny ((GroupScheme.baseChange c).map f)) :
    IsCentralIsogeny ((GroupScheme.baseChange (S.fromSpecResidueField (c t))).map f) := by
  let := (c.residueFieldMap t).hom.toAlgebra
  obtain ⟨h₁, h₂, h₃⟩ := fieldExtension_fpqc (S.residueField (c t)) (T.residueField t)
  have hsq : Spec.map (c.residueFieldMap t) ≫ S.fromSpecResidueField (c t) =
      T.fromSpecResidueField t ≫ c := c.SpecMap_residueFieldMap_fromSpecResidueField t
  have : Surjective (Spec.map (c.residueFieldMap t)) := h₁
  have : Flat (Spec.map (c.residueFieldMap t)) := h₂
  have : QuasiCompact (Spec.map (c.residueFieldMap t)) := h₃
  apply centralIsogenyFpqcReflection _ _ (Spec.map (c.residueFieldMap t))
  rw [← isCentralIsogeny_baseChange_comp_iff, hsq, isCentralIsogeny_baseChange_comp_iff]
  exact hf.baseChange _

/-- **Pointwise local criterion for central isogenies.** A homomorphism of reductive group
schemes is a central isogeny as soon as every point of the base is the image of a point of
some scheme `T ⟶ S` along which the base change is a central isogeny. -/
theorem isCentralIsogeny_of_forall_exists_baseChange (hG : IsReductive G)
    (hH : IsReductive H) (f : G ⟶ H)
    (h : ∀ s : S, ∃ (T : Scheme.{u}) (c : T ⟶ S) (t : T), c t = s ∧
      IsCentralIsogeny ((baseChange c).map f)) :
    IsCentralIsogeny f := by
  have hsurj : Surjective f.hom.hom.left := by
    constructor
    intro y
    obtain ⟨T, c, t, hct, hc⟩ := h (H.X.hom y)
    obtain ⟨z, hz₁, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := H.X.hom) (g := c)
      y t hct.symm
    obtain ⟨w, hw⟩ := hc.surjective.surj z
    have hm : ((baseChange c).map f).hom.hom.left ≫ pullback.fst H.X.hom c =
        pullback.fst G.X.hom c ≫ f.hom.hom.left := pullback.lift_fst _ _ _
    have key : (pullback.fst G.X.hom c ≫ f.hom.hom.left) w = y := by
      rw [← hm]
      exact (congrArg (fun x => (pullback.fst H.X.hom c) x) hw).trans hz₁
    exact ⟨pullback.fst G.X.hom c w, key⟩
  rw [reductiveFibrewiseCentralIsogeny S G H hG hH f hsurj]
  intro s
  obtain ⟨T, c, t, rfl, hc⟩ := h s
  have hfib := hc.residueFiber_of_baseChange c t
  exact ⟨hfib.kernel_isFinite, hfib.isCentral_kernelι⟩

/-- **Pointwise local criterion for simply connected fibres.** A group scheme has simply
connected geometric fibres as soon as every point of the base is the image of a point of
some scheme `T ⟶ S` along which the base change has simply connected geometric fibres. -/
theorem IsFibrewiseSimplyConnected.of_forall_exists_baseChange
    (h : ∀ s : S, ∃ (T : Scheme.{u}) (c : T ⟶ S) (t : T), c t = s ∧
      IsFibrewiseSimplyConnected ((GroupScheme.baseChange c).obj G)) :
    IsFibrewiseSimplyConnected G := by
  intro s
  obtain ⟨T, c, t, rfl, hc⟩ := h s
  have himage : (geometricPoint T t ≫ c)
      (IsLocalRing.closedPoint (AlgebraicClosure (T.residueField t))) = c t := by
    change c (T.fromSpecResidueField t _) = c t
    rw [Scheme.fromSpecResidueField_apply]
  have hfield := fieldSimplyConnected_iff_geometricFiber G (geometricPoint T t ≫ c)
  rw [himage] at hfield
  exact hfield.mp ((hc t).of_iso (baseChangeCompIso c (geometricPoint T t) G))

end Langlands.GroupScheme
