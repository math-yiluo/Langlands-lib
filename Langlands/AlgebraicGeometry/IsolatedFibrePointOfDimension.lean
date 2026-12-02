import Langlands.AlgebraicGeometry.FiberGeneralization
import Langlands.AlgebraicGeometry.CartierBoundaryResidueDimension
import Langlands.AlgebraicGeometry.ResidueFieldTrdegStrictDrop
import Langlands.AlgebraicGeometry.FiniteTypeDomainDimension
import Langlands.AlgebraicGeometry.FieldSmoothTopologicalKrullDimProof
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # A point isolated in its fibre from a lower bound on the dimension of the image

Let `X` be smooth of relative dimension `d` and quasi-compact over a field `k`, and let
`a : X ⟶ Y` be a morphism of `k`-schemes with `Y` locally of finite type. If the closure of the
image of `a` has topological Krull dimension at least `d`, then some closed point `x` of `X` is
the only point of its fibre `a⁻¹(a x)` specializing to `x`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

namespace Langlands.AlgebraicGeometry.IsolatedFibrePoint

open SchemeFiberGeometry

/-- A morphism locally of finite type is quasi-finite at a point which is isolated in its fibre
for the specialization order: no other point of the fibre specializes to it or from it. -/
theorem quasiFiniteAt_of_isolated {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] {x : X}
    (hsp : ∀ y : X, x ⤳ y → f y = f x → y = x) (hgen : ∀ y : X, y ⤳ x → f y = f x → y = x) :
    f.QuasiFiniteAt x := by
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (f x)) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback f _)
      inferInstance
  have : IsLocallyNoetherian (f.fiber (f x)) :=
    LocallyOfFiniteType.isLocallyNoetherian (f.fiberToSpecResidueField (f x))
  have hinj : Function.Injective (f.fiberι (f x)) := (f.fiberι (f x)).isEmbedding.injective
  have hfib : ∀ z : f.fiber (f x), f (f.fiberι (f x) z) = f x := fun z => by
    have := (f.fiberHomeo (f x) z).2
    rwa [Scheme.Hom.fiberHomeo_apply] at this
  have hx'c : IsClosed ({f.asFiber x} : Set (f.fiber (f x))) := by
    rw [← closure_subset_iff_isClosed]
    intro z hz
    have hz' : f.asFiber x ⤳ z := specializes_iff_mem_closure.mpr hz
    apply hinj
    rw [f.fiberι_asFiber]
    apply hsp
    · have := hz'.map (f.fiberι (f x)).continuous
      rwa [f.fiberι_asFiber] at this
    · exact hfib z
  have hg0 : ∀ z : f.fiber (f x), z ⤳ f.asFiber x → z = f.asFiber x := by
    intro z hz
    apply hinj
    rw [f.fiberι_asFiber]
    apply hgen
    · have := hz.map (f.fiberι (f x)).continuous
      rwa [f.fiberι_asFiber] at this
    · exact hfib z
  obtain ⟨_, ⟨(V : (f.fiber (f x)).Opens), hV, rfl⟩, hxV, -⟩ :=
    (f.fiber (f x)).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f.asFiber x)) isOpen_univ
  have : IsAffine V := hV
  have : IsNoetherianRing Γ(f.fiber (f x), V) :=
    IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : TopologicalSpace.NoetherianSpace V := noetherianSpace_of_isAffineOpen V hV
  have hxV' : f.asFiber x ∈ Set.range V.ι := (Scheme.Opens.range_ι V) ▸ hxV
  obtain ⟨xV, hxVx⟩ := hxV'
  have hVinj : Function.Injective V.ι := V.ι.isOpenEmbedding.injective
  have hc : IsClosed ({xV} : Set V.toScheme) := by
    have : V.ι ⁻¹' {f.asFiber x} = {xV} := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [← hxVx, hVinj.eq_iff]
    rw [← this]
    exact hx'c.preimage V.ι.continuous
  have hg : ∀ z : V.toScheme, z ⤳ xV → z = xV := by
    intro z hz
    apply hVinj
    rw [hxVx]
    apply hg0
    have := hz.map V.ι.continuous
    rwa [hxVx] at this
  have hopen := FiberGeneralization.isOpen_singleton_of_isClosed_of_forall_specializes hc hg
  have himg : V.ι '' {xV} = {f.asFiber x} := by rw [Set.image_singleton, hxVx]
  rw [← himg]
  exact V.ι.isOpenEmbedding.isOpenMap _ hopen

/-- At a point where a morphism is quasi-finite, no other point of the fibre specializes to it. -/
theorem isolated_of_quasiFiniteAt {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] {x : X}
    (hx : f.QuasiFiniteAt x) : ∀ y : X, y ⤳ x → f y = f x → y = x := by
  intro y hy hfy
  have ho := Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mp hx
  let y' : f.fiber (f x) := (f.fiberHomeo (f x)).symm ⟨y, hfy⟩
  have hy' : f.fiberι (f x) y' = y := f.fiberι_fiberHomeo_symm (f x) ⟨y, hfy⟩
  have hsp : y' ⤳ f.asFiber x := by
    rw [← (f.fiberι (f x)).isEmbedding.isInducing.specializes_iff, hy', f.fiberι_asFiber]
    exact hy
  have hmem : y' ∈ ({f.asFiber x} : Set (f.fiber (f x))) := hsp.mem_open ho rfl
  rw [← hy', Set.mem_singleton_iff.mp hmem, f.fiberι_asFiber]

/-- At the generic point of an integral scheme smooth of relative dimension `d` over a field,
the residue field has transcendence degree at most `d` over the field. -/
theorem residueFieldTrdeg_genericPoint_le {k : Type u} [Field k] {U : Scheme.{u}} [IsIntegral U]
    (p : U ⟶ Spec (CommRingCat.of k)) (d : ℕ) [SmoothOfRelativeDimension d p] :
    Scheme.residueFieldTrdeg p (genericPoint U) ≤ d := by
  have : Smooth p := SmoothOfRelativeDimension.smooth d p
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := genericPoint U) trivial
  let W : U.affineOpens := ⟨V, hV⟩
  have : Nonempty W.1 := ⟨⟨genericPoint U, hxV⟩⟩
  let : Algebra k Γ(U, W.1) := fieldAffineSectionsAlgebra p W
  have : Algebra.FiniteType k Γ(U, W.1) := fieldAffineSections_finiteType W
  rw [genericResidueTrdeg_affineChart W]
  have hdim := ringKrullDim_eq_finiteTypeDomainDimension k Γ(U, W.1)
  have hle : ringKrullDim Γ(U, W.1) ≤ d := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    change topologicalKrullDim (Spec Γ(U, W.1)) ≤ _
    rw [← IsHomeomorph.topologicalKrullDim_eq _ W.2.isoSpec.hom.homeomorph.isHomeomorph]
    have : SmoothOfRelativeDimension d (V.ι ≫ p) := by
      simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + d) (V.ι ≫ p))
    have : CompactSpace V := isCompact_iff_compactSpace.mp hV.isCompact
    exact fieldSmoothTopologicalKrullDim k V (V.ι ≫ p) d inferInstance inferInstance
  rw [hdim, finiteTypeDomainDimension] at hle
  have hlt : Algebra.trdeg k Γ(U, W.1) < Cardinal.aleph0 := trdeg_lt_aleph0_of_finiteType
  rw [← Cardinal.cast_toNat_of_lt_aleph0 hlt]
  exact_mod_cast hle

/-- On an integral scheme locally of finite type over a field, a morphism which does not lower
the transcendence degree of the generic residue field has a closed point that no other point of
its fibre specializes to. -/
theorem exists_isolated_of_residueFieldTrdeg_le {k : Type u} [Field k] {U Z : Scheme.{u}}
    [IsIntegral U] (p : U ⟶ Spec (CommRingCat.of k)) (q : Z ⟶ Spec (CommRingCat.of k))
    (b : U ⟶ Z) (hb : b ≫ q = p) [LocallyOfFiniteType p]
    (h : Scheme.residueFieldTrdeg p (genericPoint U) ≤
      Scheme.residueFieldTrdeg q (b (genericPoint U))) :
    ∃ x : U, IsClosed ({x} : Set U) ∧ ∀ y : U, y ⤳ x → b y = b x → y = x := by
  have : LocallyOfFiniteType (b ≫ q) := hb ▸ inferInstance
  have : LocallyOfFiniteType b := locallyOfFiniteType_of_comp b q
  have hgen : ∀ y : U, genericPoint U ⤳ y := fun y =>
    (genericPoint_spec U).specializes (Set.mem_univ y)
  have hqf : b.QuasiFiniteAt (genericPoint U) := by
    apply quasiFiniteAt_of_isolated b
    · intro y _ hby
      by_contra hne
      have h1 := residueFieldTrdeg_lt_of_ne_genericPoint p hne
      have h2 := residueFieldTrdeg_le_of_fieldHom p q b hb y
      rw [hby] at h2
      exact lt_irrefl _ (h.trans_lt (h2.trans_lt h1))
    · intro y hy _
      exact (hy.antisymm (hgen y)).eq
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x, hx, hxc⟩ := nonempty_inter_closedPoints (Z := {x : U | b.QuasiFiniteAt x})
    ⟨_, hqf⟩ b.isOpen_quasiFiniteAt.isLocallyClosed
  exact ⟨x, hxc, isolated_of_quasiFiniteAt b hx⟩

/-- For an irreducible component `C` of a scheme `X` smooth of relative dimension `d` over a
field, with Noetherian underlying space, the generic point `t` of `C` has residue transcendence
degree at most `d`, and if a morphism `a` does not lower this transcendence degree at `t`, then
`X` has a closed point which no other point of its `a`-fibre specializes to. -/
theorem exists_genericPoint_component {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ Spec (CommRingCat.of k)) (a : X ⟶ Y)
    (ha : a ≫ q = p) (d : ℕ) [SmoothOfRelativeDimension d p] [NoetherianSpace X]
    {C : Set X} (hC : C ∈ irreducibleComponents X) :
    ∃ t : X, IsGenericPoint t C ∧ Scheme.residueFieldTrdeg p t ≤ d ∧
      (Scheme.residueFieldTrdeg p t ≤ Scheme.residueFieldTrdeg q (a t) →
        ∃ x : X, IsClosed ({x} : Set X) ∧ ∀ y : X, y ⤳ x → a y = a x → y = x) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth d p
  have : IsReduced X := SmoothReducedProof.isReduced_of_smooth_over_field k X p
  let U : X.Opens :=
    ⟨(⋃₀ (irreducibleComponents X \ {C}))ᶜ, by
      rw [Set.sUnion_eq_biUnion, isOpen_compl_iff]
      exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
        fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1⟩
  have hU : closure (U : Set X) = C :=
    closure_sUnion_irreducibleComponents_sdiff_singleton
      NoetherianSpace.finite_irreducibleComponents _ hC
  have : IsIntegral U :=
    have : IrreducibleSpace U := isIrreducible_iff_irreducibleSpace.mp
      (isIrreducible_iff_closure.mp (by rw [hU]; exact hC.1))
    isIntegral_of_irreducibleSpace_of_isReduced _
  have hgen : IsGenericPoint (U.ι (genericPoint U)) C := by
    have := (genericPoint_spec U).image U.ι.continuous
    rwa [Set.image_univ, U.range_ι, hU] at this
  have : SmoothOfRelativeDimension d (U.ι ≫ p) := by
    simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + d) (U.ι ≫ p))
  have htr : Scheme.residueFieldTrdeg p (U.ι (genericPoint U)) =
      Scheme.residueFieldTrdeg (U.ι ≫ p) (genericPoint U) :=
    residueFieldTrdeg_eq_of_fieldOpenImmersion (U.ι ≫ p) p U.ι rfl _
  refine ⟨_, hgen, htr ▸ residueFieldTrdeg_genericPoint_le (U.ι ≫ p) d, fun hle => ?_⟩
  rw [htr] at hle
  have : LocallyOfFiniteType p := inferInstance
  obtain ⟨x, hx, hiso⟩ := exists_isolated_of_residueFieldTrdeg_le (U.ι ≫ p) q (U.ι ≫ a)
    (by rw [Category.assoc, ha]) hle
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  refine ⟨U.ι x, Scheme.Hom.closedPoints_subset_preimage_closedPoints U.ι hx, ?_⟩
  intro y hy hay
  have hxU : U.ι x ∈ (U : Set X) := by
    rw [← U.range_ι]; exact ⟨x, rfl⟩
  have hyU : y ∈ Set.range U.ι := by
    rw [U.range_ι]; exact hy.mem_open U.isOpen hxU
  obtain ⟨y', rfl⟩ := hyU
  have hy' : y' ⤳ x := U.ι.isOpenEmbedding.isInducing.specializes_iff.mp hy
  rw [hiso y' hy' (by simpa only [Scheme.Hom.comp_apply] using hay)]

/-- A cardinal strictly below a cardinal bounded by `d : ℕ` is at most `d - 1`, and `1 ≤ d`. -/
theorem cardinal_le_pred_of_lt {c c' : Cardinal} {d : ℕ} (h : c < c') (h' : c' ≤ d) :
    c ≤ ((d - 1 : ℕ) : Cardinal) ∧ 1 ≤ d := by
  have hcd : c < d := h.trans_le h'
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp (hcd.trans (Cardinal.natCast_lt_aleph0))
  have hn : n < d := by exact_mod_cast hcd
  exact ⟨by exact_mod_cast (by omega : n ≤ d - 1), by omega⟩

/-- **A point isolated in its fibre.** Let `X` be smooth of relative dimension `d` and
quasi-compact over a field `k`, and `a : X ⟶ Y` a morphism over `k` with `Y` locally of finite
type over `k`. If the closure of the image of `a` has topological Krull dimension at least `d`,
then some closed point `x` of `X` is the only point of its fibre `a⁻¹(a x)` specializing to
`x`. -/
theorem exists_isolated_of_le_topologicalKrullDim {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ Spec (CommRingCat.of k)) (a : X ⟶ Y)
    (ha : a ≫ q = p) (d : ℕ) [SmoothOfRelativeDimension d p] [QuasiCompact p]
    [LocallyOfFiniteType q]
    (hdim : (d : WithBot ℕ∞) ≤ topologicalKrullDim (closure (Set.range a))) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ ∀ y : X, y ⤳ x → a y = a x → y = x := by
  have : Smooth p := SmoothOfRelativeDimension.smooth d p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  have hcomps := NoetherianSpace.finite_irreducibleComponents (α := X)
  have hcomp : ∀ C ∈ irreducibleComponents X, ∃ t : X, IsGenericPoint t C ∧
      Scheme.residueFieldTrdeg p t ≤ d ∧
      (Scheme.residueFieldTrdeg p t ≤ Scheme.residueFieldTrdeg q (a t) →
        ∃ x : X, IsClosed ({x} : Set X) ∧ ∀ y : X, y ⤳ x → a y = a x → y = x) :=
    fun C hC => exists_genericPoint_component p q a ha d hC
  by_contra hcon
  rcases (closure (Set.range a)).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
  · have hbot : topologicalKrullDim (closure (Set.range a)) ≤ ⊥ := by
      apply topologicalKrullDim_le_of_forall_exists_specializes isClosed_closure
      intro z hz
      rw [he] at hz
      exact absurd hz (Set.notMem_empty z)
    have := hdim.trans hbot
    simp at this
  have : Nonempty X := by
    by_contra hX
    rw [not_nonempty_iff] at hX
    rw [Set.range_eq_empty a, closure_empty] at hz₀
    exact hz₀
  choose! t htg htd hti using hcomp
  have hlt : ∀ C ∈ irreducibleComponents X,
      Scheme.residueFieldTrdeg q (a (t C)) < Scheme.residueFieldTrdeg p (t C) :=
    fun C hC => lt_of_not_ge fun h => hcon (hti C hC h)
  have hsub : closure (Set.range a) ⊆ ⋃ C ∈ irreducibleComponents X, closure {a (t C)} := by
    apply closure_minimal
    · rintro _ ⟨y, rfl⟩
      have hy : y ∈ ⋃₀ irreducibleComponents X := by
        rw [sUnion_irreducibleComponents]; exact Set.mem_univ y
      obtain ⟨C, hC, hyC⟩ := Set.mem_sUnion.mp hy
      have hty : t C ⤳ y := (htg C hC).specializes hyC
      exact Set.mem_biUnion hC (specializes_iff_mem_closure.mp (hty.map a.continuous))
    · exact hcomps.isClosed_biUnion fun C _ => isClosed_closure
  have hbd : topologicalKrullDim (closure (Set.range a)) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
    apply topologicalKrullDim_le_of_forall_exists_specializes isClosed_closure
    intro z hz
    obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp (hsub hz)
    refine ⟨a (t C), specializes_iff_mem_closure.mpr hzC, ?_⟩
    exact Scheme.topologicalKrullDim_closure_singleton_le_of_residueFieldTrdeg_le q _ _
      (cardinal_le_pred_of_lt (hlt C hC) (htd C hC)).1
  obtain ⟨C, hC, -⟩ := Set.mem_iUnion₂.mp (hsub hz₀)
  have hd1 := (cardinal_le_pred_of_lt (hlt C hC) (htd C hC)).2
  have h2 := hdim.trans hbd
  have h3 : d ≤ d - 1 := by exact_mod_cast h2
  omega

end Langlands.AlgebraicGeometry.IsolatedFibrePoint
