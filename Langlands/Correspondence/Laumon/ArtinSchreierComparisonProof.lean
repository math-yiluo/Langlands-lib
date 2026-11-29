import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.ArtinSchreierPullback

noncomputable section

universe u

/-!
# Proof of the affine Artin–Schreier cohomology formulas

This module proves `AffineArtinSchreierCohomologyStatement` (Katz 1986, (1.4.5), p. 80): for a
prime `p` and a ring `B` in which `p` vanishes, the long exact cohomology sequence of the
Artin–Schreier sequence `0 → ker ℘ → 𝔾ₐ → 𝔾ₐ → 0` on `Spec B`, together with
`H¹(Spec B, 𝔾ₐ) = 0`, gives the invariants and degree-one formulas; the higher vanishing is
weil-conjectures's `subsingleton_sheafH_constantZMod_of_isAffine`; naturality of the class map
follows from `constantZModPullback_map_δSucc` and the computation of the pullback on global
sections of `𝔾ₐ` in `Langlands.Correspondence.Laumon.ArtinSchreierPullback`.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace Langlands.Henniart.Laumon

section General

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{u + 1}] [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]

/-- In degree `0`, the map on cohomology induced by a monomorphism of sheaves is injective. -/
theorem sheafH_map_zero_injective {F G : Sheaf J AddCommGrpCat.{u + 1}} (f : F ⟶ G) [Mono f] :
    Function.Injective (Sheaf.H.map f 0) := by
  intro x y h
  apply Abelian.Ext.addEquiv₀.injective
  have := congrArg Abelian.Ext.addEquiv₀ h
  rw [Sheaf.H.addEquiv₀_map, Sheaf.H.addEquiv₀_map] at this
  exact (cancel_mono f).1 this

/-- The zero morphism of sheaves induces the zero map on cohomology. -/
theorem sheafH_map_zero_apply {F G : Sheaf J AddCommGrpCat.{u + 1}} (n : ℕ) (x : Sheaf.H F n) :
    Sheaf.H.map (0 : F ⟶ G) n x = 0 := by
  rw [Sheaf.H.map_apply, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

/-- The map on cohomology induced by an isomorphism of sheaves is bijective. -/
theorem sheafH_map_bijective_of_iso {F G : Sheaf J AddCommGrpCat.{u + 1}} (e : F ≅ G) (n : ℕ) :
    Function.Bijective (Sheaf.H.map e.hom n) :=
  Function.bijective_iff_has_inverse.2 ⟨Sheaf.H.map e.inv n,
    fun x ↦ by rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply],
    fun x ↦ by rw [← Sheaf.H.map_comp_apply, e.inv_hom_id, Sheaf.H.map_id_apply]⟩

/-- The map on cohomology induced by the inverse of an isomorphism of sheaves is bijective. -/
theorem sheafH_map_inv_bijective {F G : Sheaf J AddCommGrpCat.{u + 1}} (e : F ≅ G) (n : ℕ) :
    Function.Bijective (Sheaf.H.map e.inv n) :=
  sheafH_map_bijective_of_iso e.symm n

end General

section Affine

variable (p : ℕ) [Fact p.Prime] (B : Type u) [CommRing B] (hB : (p : B) = 0)

/-- `H⁰(Spec B, ℤ/p) → B` is injective: `ℤ/p ⟶ 𝔾ₐ` is a monomorphism. -/
theorem artinSchreierInvariantsMap_injective :
    Function.Injective (artinSchreierInvariantsMap p B hB) := by
  have hX := natCast_eq_zero_Γ_Spec p B hB
  have : Mono ((Spec (.of B)).constantZModToGaSheaf p hX) := by
    rw [← constantZModIsoKernelGaArtinSchreier_hom_comp_ι]
    infer_instance
  intro x y h
  apply sheafH_map_zero_injective ((Spec (.of B)).constantZModToGaSheaf p hX)
  apply (Sheaf.H.equiv₀ (Spec (.of B)).gaSheaf (Scheme.isTerminalEtale (Spec (.of B)))).injective
  apply ULift.ext
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).hom).1 h

/-- The image of `H⁰(Spec B, ℤ/p) → B` is the kernel of `x ↦ xᵖ - x`: exactness of
`H⁰(ker ℘) → H⁰(𝔾ₐ) → H⁰(𝔾ₐ)`. -/
theorem artinSchreierInvariantsMap_range :
    (artinSchreierInvariantsMap p B hB).range = (artinSchreierAddHom p hB).ker := by
  have hX := natCast_eq_zero_Γ_Spec p B hB
  ext a
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker, artinSchreierAddHom_apply]
  constructor
  · rintro ⟨x, rfl⟩
    set s := Sheaf.H.equiv₀ (Spec (.of B)).gaSheaf (Scheme.isTerminalEtale (Spec (.of B)))
      (Sheaf.H.map ((Spec (.of B)).constantZModToGaSheaf p hX) 0 x)
    have h1 : ((Spec (.of B)).gaArtinSchreier p hX).hom.app (op _) s = 0 := by
      refine (Sheaf.H.equiv₀_naturality _ _ _).trans ?_
      refine (congrArg _ (Sheaf.H.map_comp_apply _ _ _).symm).trans ?_
      rw [Scheme.constantZModToGaSheaf_comp_gaArtinSchreier, sheafH_map_zero_apply, map_zero]
    have h2 : (ULift.down (α := Γ(Spec (.of B), ⊤)) s) ^ p -
        ULift.down (α := Γ(Spec (.of B), ⊤)) s = 0 :=
      congrArg (ULift.down (α := Γ(Spec (.of B), ⊤))) h1
    change ((Scheme.ΓSpecIso (.of B)).hom (ULift.down (α := Γ(Spec (.of B), ⊤)) s)) ^ p -
      (Scheme.ΓSpecIso (.of B)).hom (ULift.down (α := Γ(Spec (.of B), ⊤)) s) = 0
    rw [← map_pow, ← map_sub, h2, map_zero]
  · intro ha
    let t : ULift.{u + 1} Γ(Spec (.of B), ⊤) := ULift.up ((Scheme.ΓSpecIso (.of B)).inv a)
    have ht : Sheaf.H.map ((Spec (.of B)).gaArtinSchreier p hX) 0
        ((Sheaf.H.equiv₀ (Spec (.of B)).gaSheaf (Scheme.isTerminalEtale (Spec (.of B)))).symm t) =
          0 := by
      refine (Sheaf.H.equiv₀_symm_naturality _ _ _).trans ?_
      have : ((Spec (.of B)).gaArtinSchreier p hX).hom.app
          (op (etaleTop (Spec (.of B)))) t = 0 := by
        apply ULift.ext
        change ((Scheme.ΓSpecIso (.of B)).inv a) ^ p - (Scheme.ΓSpecIso (.of B)).inv a = 0
        rw [← map_pow, ← map_sub, ha, map_zero]
      rw [this, map_zero]
    obtain ⟨y, hy⟩ : ∃ y : Sheaf.H (kernel ((Spec (.of B)).gaArtinSchreier p hX)) 0,
        Sheaf.H.map (kernel.ι ((Spec (.of B)).gaArtinSchreier p hX)) 0 y =
          (Sheaf.H.equiv₀ (Spec (.of B)).gaSheaf (Scheme.isTerminalEtale (Spec (.of B)))).symm t :=
      (Sheaf.H.exact_map_map ((Spec (.of B)).artinSchreierSequence_shortExact p hX) 0 _).1 ht
    refine ⟨Sheaf.H.map ((Spec (.of B)).constantZModIsoKernelGaArtinSchreier p hX).inv 0 y, ?_⟩
    have hc : Sheaf.H.map ((Spec (.of B)).constantZModToGaSheaf p hX) 0
        (Sheaf.H.map ((Spec (.of B)).constantZModIsoKernelGaArtinSchreier p hX).inv 0 y) =
          (Sheaf.H.equiv₀ (Spec (.of B)).gaSheaf (Scheme.isTerminalEtale (Spec (.of B)))).symm t := by
      rw [← Sheaf.H.map_comp_apply, ← constantZModIsoKernelGaArtinSchreier_hom_comp_ι,
        Iso.inv_hom_id_assoc]
      exact hy
    change (Scheme.ΓSpecIso (.of B)).hom (ULift.down (α := Γ(Spec (.of B), ⊤))
      (Sheaf.H.equiv₀ (Spec (.of B)).gaSheaf (Scheme.isTerminalEtale (Spec (.of B)))
        (Sheaf.H.map ((Spec (.of B)).constantZModToGaSheaf p hX) 0
          (Sheaf.H.map ((Spec (.of B)).constantZModIsoKernelGaArtinSchreier p hX).inv 0 y)))) = a
    rw [hc]
    erw [AddEquiv.apply_symm_apply]
    exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of B)) a

/-- The class map is the connecting map on global sections of the Artin–Schreier sequence,
followed by `ker ℘ ≅ ℤ/p`. -/
theorem artinSchreierCohomologyClass_eq_δSections (b : B) :
    artinSchreierCohomologyClass p B hB b =
      Sheaf.H.map ((Spec (.of B)).constantZModIsoKernelGaArtinSchreier p
          (natCast_eq_zero_Γ_Spec p B hB)).inv 1
        (Sheaf.H.δSections ((Spec (.of B)).artinSchreierSequence_shortExact p
            (natCast_eq_zero_Γ_Spec p B hB)) (Scheme.isTerminalEtale (Spec (.of B)))
          (ULift.up ((Scheme.ΓSpecIso (.of B)).inv b))) :=
  rfl

/-- The class map `B → H¹(Spec B, ℤ/p)` is surjective, since `H¹(Spec B, 𝔾ₐ) = 0`. -/
theorem artinSchreierCohomologyClass_surjective :
    Function.Surjective (artinSchreierCohomologyClass p B hB) := by
  have hX := natCast_eq_zero_Γ_Spec p B hB
  have : Subsingleton (Sheaf.H ((Spec (.of B)).artinSchreierSequence p hX).X₂ 1) :=
    (Spec (.of B)).subsingleton_sheafH_gaSheaf_of_isAffine 0
  intro z
  obtain ⟨w, rfl⟩ :=
    (sheafH_map_inv_bijective ((Spec (.of B)).constantZModIsoKernelGaArtinSchreier p hX) 1).2 z
  obtain ⟨t, rfl⟩ := Sheaf.H.surjective_δ ((Spec (.of B)).artinSchreierSequence_shortExact p hX)
    (Scheme.isTerminalEtale (Spec (.of B))) w
  refine ⟨(Scheme.ΓSpecIso (.of B)).hom (ULift.down (α := Γ(Spec (.of B), ⊤)) t), ?_⟩
  rw [artinSchreierCohomologyClass_eq_δSections]
  congr 2
  apply ULift.ext
  exact Iso.hom_inv_id_apply (Scheme.ΓSpecIso (.of B)) _

/-- The kernel of the class map `B → H¹(Spec B, ℤ/p)` is `(F - 1)B`: exactness of
`H⁰(𝔾ₐ) → H⁰(𝔾ₐ) → H¹(ker ℘)`. -/
theorem artinSchreierCohomologyClass_ker :
    (artinSchreierCohomologyClass p B hB).ker = artinSchreierRange p B hB := by
  have hX := natCast_eq_zero_Γ_Spec p B hB
  ext b
  rw [AddMonoidHom.mem_ker, artinSchreierCohomologyClass_eq_δSections, AddMonoidHom.mem_range]
  have key : Sheaf.H.δSections ((Spec (.of B)).artinSchreierSequence_shortExact p hX)
        (Scheme.isTerminalEtale (Spec (.of B))) (ULift.up ((Scheme.ΓSpecIso (.of B)).inv b)) = 0 ↔
      ULift.up ((Scheme.ΓSpecIso (.of B)).inv b) ∈ (AddCommGrpCat.Hom.hom
        (((Spec (.of B)).artinSchreierSequence p hX).g.hom.app
          (op (etaleTop (Spec (.of B)))))).range := by
    exact AddMonoidHom.mem_ker.symm.trans (SetLike.ext_iff.1 (Sheaf.H.ker_δ
      ((Spec (.of B)).artinSchreierSequence_shortExact p hX)
      (Scheme.isTerminalEtale (Spec (.of B)))) _)
  constructor
  · intro h
    have h' := (sheafH_map_inv_bijective
      ((Spec (.of B)).constantZModIsoKernelGaArtinSchreier p hX) 1).1 (h.trans (map_zero _).symm)
    obtain ⟨y, hy⟩ := key.1 h'
    refine ⟨(Scheme.ΓSpecIso (.of B)).hom (ULift.down (α := Γ(Spec (.of B), ⊤)) y), ?_⟩
    have h := congrArg (fun z ↦ (Scheme.ΓSpecIso (.of B)).hom (ULift.down (α := Γ(Spec (.of B), ⊤)) z)) hy
    simp only at h
    rw [Iso.inv_hom_id_apply] at h
    rw [← h, artinSchreierAddHom_apply]
    change _ = (Scheme.ΓSpecIso (.of B)).hom ((ULift.down (α := Γ(Spec (.of B), ⊤)) y) ^ p -
      ULift.down (α := Γ(Spec (.of B), ⊤)) y)
    rw [map_sub, map_pow]
  · rintro ⟨c, rfl⟩
    refine (congrArg _ (key.2 ⟨ULift.up ((Scheme.ΓSpecIso (.of B)).inv c), ?_⟩)).trans
      (map_zero _)
    apply ULift.ext
    change ((Scheme.ΓSpecIso (.of B)).inv c) ^ p - (Scheme.ΓSpecIso (.of B)).inv c = _
    rw [← map_pow, ← map_sub]
    rfl

include hB in
/-- `Hᵠ(Spec B, ℤ/p) = 0` for `q ≥ 2`. -/
theorem subsingleton_sheafH_constantZMod_Spec (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (Sheaf.H ((Spec (.of B)).constantZMod p) q) :=
  Scheme.subsingleton_sheafH_constantZMod_of_isAffine _ p (natCast_eq_zero_Γ_Spec p B hB) q hq

/-- **Naturality of the Artin–Schreier class.** For a ring map `φ : B → C`, the pullback along
`Spec φ` of the class of `b` is the class of `φ b`. -/
theorem constantZModPullback_artinSchreierCohomologyClass (C : Type u) [CommRing C]
    (φ : B →+* C) (b : B) :
    constantZModPullback p (Spec.map (CommRingCat.ofHom φ)) 1
        (artinSchreierCohomologyClass p B hB b) =
      artinSchreierCohomologyClass p C (natCast_eq_zero_of_ringHom p φ hB) (φ b) := by
  have hY := natCast_eq_zero_Γ_Spec p B hB
  have hX := natCast_eq_zero_Γ_Spec p C (natCast_eq_zero_of_ringHom p φ hB)
  refine (constantZModPullback_map_δSucc (Spec.map (CommRingCat.ofHom φ)) p hY hX _).trans ?_
  refine congrArg (Sheaf.H.map ((Spec (.of C)).constantZModIsoKernelGaArtinSchreier p hX).inv 1)
    (congrArg (Sheaf.H.δSucc ((Spec (.of C)).artinSchreierSequence_shortExact p hX) 0) ?_)
  apply (Sheaf.H.equiv₀ (Spec (.of C)).gaSheaf (Scheme.isTerminalEtale (Spec (.of C)))).injective
  apply ULift.ext
  refine (equiv₀_map_upperStarGaSheafToGaSheaf_cohomologyMap _ _).trans ?_
  erw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  exact (congrArg (fun ψ : CommRingCat.of B ⟶ Γ(Spec (.of C), ⊤) ↦ ψ b)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm

end Affine

/-- **Artin–Schreier cohomology of affine schemes** (Katz 1986, (1.4.5), p. 80). -/
theorem affineArtinSchreierCohomology : AffineArtinSchreierCohomologyStatement.{u} :=
  fun p _ B _ hB ↦ ⟨artinSchreierInvariantsMap_injective p B hB,
    artinSchreierInvariantsMap_range p B hB, artinSchreierCohomologyClass_surjective p B hB,
    artinSchreierCohomologyClass_ker p B hB, subsingleton_sheafH_constantZMod_Spec p B hB,
    fun C _ φ b ↦ constantZModPullback_artinSchreierCohomologyClass p B hB C φ b⟩

end Langlands.Henniart.Laumon
