import Langlands.Endoscopy.Rigid.CorollaryStatement
import Langlands.GroupScheme.Reductive.CentralTorusSurjectivityProof
import Langlands.AlgebraicGeometry.SurjectiveReducedEpi
import Langlands.GroupScheme.Derived.CenterReduction
import Langlands.GroupScheme.Derived.CentralIntersectionProof
import Langlands.GroupScheme.RepresentedSubgroup
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Langlands.Endoscopy.LocalDuality.SectionH1
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessProof

/-! # The centre of the derived subgroup of a connected reductive group -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k] {G D Z : GroupScheme (Spec (CommRingCat.of k))}

/-- The centre of the derived subgroup is the pullback of the centre of `G`. -/
theorem IsConnectedReductive.center_eq_comap_of_isDerivedSubgroup {d : D ⟶ G}
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup d) :
    center D = (center G).comap d := by
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨Z, i, -, -, -, -, hc, hs⟩ := reductiveCentralTorusSurjectivity k G D d hG hd
  have : Epi (subgroupProductMap i d) := hG.epi_subgroupProductMap_of_surjective i d hs
  exact center_eq_comap_of_epi_subgroupProductMap i hc d hd.1

/-- The centre of the derived subgroup is central in `G`. -/
theorem IsConnectedReductive.isCentral_derivedCentre {d : D ⟶ G} {zd : Z ⟶ D}
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup d) (hz : IsSchemeTheoreticCenter zd) :
    IsCentral (zd ≫ d) := by
  intro T x
  have hx : x ≫ zd.hom.hom ∈ (SubgroupFunctor.range zd).carrier T :=
    SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩
  rw [hz.2, hG.center_eq_comap_of_isDerivedSubgroup hd, SubgroupFunctor.mem_comap] at hx
  simpa only [Grp.comp_hom_hom, Category.assoc] using hx

/-- The centre of the derived subgroup is a monomorphism into `G`. -/
theorem mono_derivedCentre {d : D ⟶ G} {zd : Z ⟶ D}
    (hd : IsDerivedSubgroup d) (hz : IsSchemeTheoreticCenter zd) :
    Mono (zd ≫ d).hom.hom := by
  have : IsClosedImmersion d.hom.hom.left := hd.1
  have : IsClosedImmersion zd.hom.hom.left := hz.1
  have : Mono d.hom.hom := Over.mono_of_mono_left _
  have : Mono zd.hom.hom := Over.mono_of_mono_left _
  rw [Grp.comp_hom_hom]
  infer_instance

/-- The centre of the derived subgroup of a connected reductive group is finite. -/
theorem IsConnectedReductive.isFinite_derivedCentre {d : D ⟶ G} {zd : Z ⟶ D}
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup d) (hz : IsSchemeTheoreticCenter zd) :
    IsFinite Z.X.hom := by
  obtain ⟨C, c, hc, hr, hfin⟩ := derivedCentralIntersectionFiniteness k G D d hG hd
  have : IsClosedImmersion c.hom.hom.left := hc
  have : Mono c.hom.hom := Over.mono_of_mono_left _
  have : IsClosedImmersion zd.hom.hom.left := hz.1
  have : Mono zd.hom.hom := Over.mono_of_mono_left _
  have h₁ : (SubgroupFunctor.range c).IsRepresentedBy zd :=
    ⟨inferInstance, by rw [hz.2, hr, hG.center_eq_comap_of_isDerivedSubgroup hd]⟩
  have h₂ : (SubgroupFunctor.range c).IsRepresentedBy c := ⟨inferInstance, rfl⟩
  let e := h₁.isoOfIsRepresentedBy h₂
  have : IsFinite C.X.hom := hfin
  have : IsIso e.hom.hom.hom.left :=
    ⟨e.inv.hom.hom.left, by
      rw [← Over.comp_left, ← Grp.comp_hom_hom, e.hom_inv_id]
      rfl, by
      rw [← Over.comp_left, ← Grp.comp_hom_hom, e.inv_hom_id]
      rfl⟩
  rw [← Over.w e.hom.hom.hom]
  infer_instance

/-- Over an algebraically closed field `K`, a surjective quasi-compact morphism locally of finite
type lifts every `K`-point: the fibre is nonempty and of finite type over `K`, so a closed point of
it is a `K`-point. -/
theorem exists_affinePoint_lift {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) [Surjective f.left]
    [LocallyOfFiniteType f.left] [QuasiCompact f.left]
    (y : (algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k K)) ⟶ Y) :
    ∃ x : (algSpec (CommRingCat.of k)).obj (Opposite.op (CommAlgCat.of k K)) ⟶ X,
      x ≫ f = y := by
  let b : Spec (CommRingCat.of K) ⟶ Y.left := y.left
  let P : Scheme.{u} := pullback f.left b
  let g : P ⟶ Spec (CommRingCat.of K) := pullback.snd f.left b
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace g
  obtain ⟨p, -⟩ := (inferInstance : Surjective g).surj (default : Spec (CommRingCat.of K))
  have : Nonempty P := ⟨p⟩
  obtain ⟨c, -, hc⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := P))
  have hσ : pointOfClosedPoint g c hc ≫ pullback.snd f.left b = 𝟙 _ :=
    pointOfClosedPoint_comp g c hc
  have hσ' : (pointOfClosedPoint g c hc ≫ pullback.fst f.left b) ≫ f.left = y.left := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hσ, Category.id_comp]
  refine ⟨Over.homMk (pointOfClosedPoint g c hc ≫ pullback.fst f.left b) ?_, ?_⟩
  · rw [← Over.w f]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Y.hom) hσ').trans (Over.w y))
  · exact Over.OverMorphism.ext hσ'

/-- A homomorphism of group schemes that is surjective, quasi-compact and locally of finite type
is surjective on points with coefficients in an algebraically closed field. -/
theorem affinePointsTarget_surjective_of_isAlgClosed (K : Type u) [Field K] [Algebra k K]
    [IsAlgClosed K] {G H : GroupScheme (Spec (CommRingCat.of k))} (f : G ⟶ H)
    [Surjective f.hom.hom.left] [LocallyOfFiniteType f.hom.hom.left]
    [QuasiCompact f.hom.hom.left] :
    Function.Surjective (G.affinePointsTarget f (CommAlgCat.of k K)) :=
  fun y => exists_affinePoint_lift f.hom.hom y

/-- An adjoint quotient is surjective on points with coefficients in an algebraically closed
field. -/
theorem IsAdjointQuotient.affinePointsTarget_surjective {A : GroupScheme (Spec (CommRingCat.of k))}
    {p : G ⟶ A} (hp : IsAdjointQuotient p) (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K] :
    Function.Surjective (G.affinePointsTarget p (CommAlgCat.of k K)) := by
  have := hp.isConnectedReductive.isAffineHom
  have := hp.isAdjoint.isSemisimple.isConnectedReductive.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine A.X.left := isAffine_of_isAffineHom A.X.hom
  have : Surjective p.hom.hom.left := hp.surjective
  have : LocallyOfFinitePresentation p.hom.hom.left := hp.locallyOfFinitePresentation
  exact affinePointsTarget_surjective_of_isAlgClosed K p

/-- For an adjoint quotient `p`, a point lies in the centre exactly when `p` kills it. -/
theorem IsAdjointQuotient.mem_center_iff {A : GroupScheme (Spec (CommRingCat.of k))}
    {p : G ⟶ A} (hp : IsAdjointQuotient p) {T : Over (Spec (CommRingCat.of k))} (x : T ⟶ G.X) :
    x ∈ (center G).carrier T ↔ x ≫ p.hom.hom = 1 := by
  rw [← hp.kernelCenter.2, mem_range_kernelι_iff]

/-- Over an algebraically closed field, every point of a connected reductive group is the
product of a central point and a point of the derived subgroup. -/
theorem IsConnectedReductive.exists_central_mul_derived {d : D ⟶ G}
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup d) (K : Type u) [Field K] [Algebra k K]
    [IsAlgClosed K] (g : G.affinePoints (CommAlgCat.of k K)) :
    ∃ (c : G.affinePoints (CommAlgCat.of k K)) (e : D.affinePoints (CommAlgCat.of k K)),
      c ∈ (center G).carrier _ ∧ g = c * D.affinePointsTarget d (CommAlgCat.of k K) e := by
  obtain ⟨Zt, i, hZa, hZl, -, hi, hc, hs⟩ := reductiveCentralTorusSurjectivity k G D d hG hd
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsClosedImmersion d.hom.hom.left := hd.1
  have : Surjective (subgroupProductMap i d).left := ⟨hs⟩
  have := hG.smooth
  have : LocallyOfFiniteType D.X.hom := by rw [← Over.w d.hom.hom]; infer_instance
  have : IsAffine D.X.left := by
    have : IsAffineHom D.X.hom := by rw [← Over.w d.hom.hom]; infer_instance
    exact isAffine_of_isAffineHom D.X.hom
  have : IsAffine Zt.toGrp.X.left := isAffine_of_isAffineHom Zt.toGrp.X.hom
  have hP : LocallyOfFiniteType (Zt.toGrp.X ⊗ D.X).hom := by
    rw [Over.tensorObj_hom]; infer_instance
  have : IsAffine (Zt.toGrp.X ⊗ D.X).left := by
    change IsAffine (pullback Zt.toGrp.X.hom D.X.hom); infer_instance
  have : LocallyOfFiniteType (subgroupProductMap i d).left := by
    have : LocallyOfFiniteType ((subgroupProductMap i d).left ≫ G.X.hom) := by
      rw [Over.w]; exact hP
    exact locallyOfFiniteType_of_comp _ G.X.hom
  have : QuasiCompact (subgroupProductMap i d).left := inferInstance
  obtain ⟨x, hx⟩ := exists_affinePoint_lift (subgroupProductMap i d) g
  refine ⟨x ≫ CartesianMonoidalCategory.fst _ _ ≫ i.hom.hom,
    x ≫ CartesianMonoidalCategory.snd _ _, ?_, ?_⟩
  · simpa only [Category.assoc] using
      (center G).comp_mem x (hc _ (CartesianMonoidalCategory.fst _ _))
  · rw [← hx, subgroupProductMap, MonObj.comp_mul]
    rfl

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Rigid

open GroupScheme

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G D Zd Gbar Gad : GroupScheme (Spec (CommRingCat.of F))} {d : D ⟶ G} {zd : Zd ⟶ D}
  {q : G ⟶ Gbar} {a : Gbar ⟶ Gad}

local notation "𝔸" => CommAlgCat.of F K

omit [Field K] in
/-- On points, the map induced by a composite `q ≫ a` is the composite of the induced maps. -/
theorem affinePointsTarget_comp_apply' {A : CommAlgCat.{u} (CommRingCat.of F)}
    (g : G.affinePoints A) :
    Gbar.affinePointsTarget a A (G.affinePointsTarget q A g) =
      G.affinePointsTarget (q ≫ a) A g := by
  simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

/-- A `K`-point of the derived subgroup killed by the adjoint quotient lies in the centre of the
derived subgroup. -/
theorem derived_mem_pointSubgroup_of_adjoint (hG : IsConnectedReductive G)
    (hd : IsDerivedSubgroup d) (hz : IsSchemeTheoreticCenter zd) (hp : IsAdjointQuotient (q ≫ a))
    (e : D.affinePoints 𝔸)
    (he : G.affinePointsTarget (q ≫ a) 𝔸 (D.affinePointsTarget d 𝔸 e) = 1) :
    D.affinePointsTarget d 𝔸 e ∈ pointSubgroup K (zd ≫ d) := by
  have h1 : e ≫ d.hom.hom ∈ (center G).carrier _ := (hp.mem_center_iff _).mpr he
  have h2 : e ∈ (center D).carrier _ := by
    rw [hG.center_eq_comap_of_isDerivedSubgroup hd, SubgroupFunctor.mem_comap]
    exact h1
  rw [← hz.2, SubgroupFunctor.mem_range] at h2
  obtain ⟨x, hx⟩ := h2
  refine ⟨x, ?_⟩
  change x ≫ (zd ≫ d).hom.hom = e ≫ d.hom.hom
  rw [Grp.comp_hom_hom, ← Category.assoc, hx]

/-- The kernel of `Ḡ(K) → G_ad(K)` is central in `Ḡ(K)`. -/
theorem adjoint_kernel_commute (hp : IsAdjointQuotient (q ≫ a))
    (hq : Function.Surjective (G.affinePointsTarget q 𝔸)) (x : Gbar.affinePoints 𝔸)
    (hx : Gbar.affinePointsTarget a 𝔸 x = 1) (y : Gbar.affinePoints 𝔸) : x * y = y * x := by
  obtain ⟨g, rfl⟩ := hq x
  obtain ⟨g', rfl⟩ := hq y
  rw [affinePointsTarget_comp_apply'] at hx
  have hg : g ∈ (center G).carrier _ := (hp.mem_center_iff g).mpr hx
  have hcomm : g * g' = g' * g := by
    simpa only [Category.id_comp] using (hg _ (𝟙 _) g').eq
  rw [← map_mul, hcomm, map_mul]

/-- Over an algebraically closed field, `G_ad(K) → Ḡ(K)` has a Galois-equivariant homomorphic
section, obtained by lifting through the derived subgroup: the derived subgroup surjects onto
`G_ad(K)`, and two lifts differ by a point of the centre of the derived subgroup, which `q`
kills. -/
theorem exists_adjoint_section [IsAlgClosed K] (hG : IsConnectedReductive G)
    (hd : IsDerivedSubgroup d) (hz : IsSchemeTheoreticCenter zd) (hp : IsAdjointQuotient (q ≫ a))
    (hker : ∀ g : G.affinePoints 𝔸,
      G.affinePointsTarget q 𝔸 g = 1 ↔ g ∈ pointSubgroup K (zd ≫ d)) :
    ∃ s : Gad.affinePoints 𝔸 →* Gbar.affinePoints 𝔸,
      (∀ (σ : K ≃ₐ[F] K) y, s (σ • y) = σ • s y) ∧
      ∀ y, Gbar.affinePointsTarget a 𝔸 (s y) = y := by
  have hsurj : ∀ y : Gad.affinePoints 𝔸,
      ∃ e, G.affinePointsTarget (q ≫ a) 𝔸 (D.affinePointsTarget d 𝔸 e) = y := by
    intro y
    obtain ⟨g, rfl⟩ := hp.affinePointsTarget_surjective K y
    obtain ⟨c, e, hc, rfl⟩ := hG.exists_central_mul_derived hd K g
    have hc' : G.affinePointsTarget (q ≫ a) 𝔸 c = 1 := (hp.mem_center_iff c).mp hc
    exact ⟨e, by rw [map_mul, hc', one_mul]⟩
  have hwd : ∀ e e' : D.affinePoints 𝔸,
      G.affinePointsTarget (q ≫ a) 𝔸 (D.affinePointsTarget d 𝔸 e) =
        G.affinePointsTarget (q ≫ a) 𝔸 (D.affinePointsTarget d 𝔸 e') →
      G.affinePointsTarget q 𝔸 (D.affinePointsTarget d 𝔸 e) =
        G.affinePointsTarget q 𝔸 (D.affinePointsTarget d 𝔸 e') := by
    intro e e' h
    have h1 : G.affinePointsTarget (q ≫ a) 𝔸 (D.affinePointsTarget d 𝔸 (e⁻¹ * e')) = 1 := by
      rw [map_mul, map_mul, map_inv, map_inv, h, inv_mul_cancel]
    have h2 := (hker _).mpr (derived_mem_pointSubgroup_of_adjoint hG hd hz hp _ h1)
    rw [map_mul, map_mul, map_inv, map_inv] at h2
    exact inv_mul_eq_one.mp h2
  choose e he using hsurj
  have h1 : G.affinePointsTarget q 𝔸 (D.affinePointsTarget d 𝔸 (e 1)) = 1 := by
    rw [hwd (e 1) 1 (by rw [he, map_one, map_one]), map_one, map_one]
  have h2 : ∀ y y' : Gad.affinePoints 𝔸,
      G.affinePointsTarget q 𝔸 (D.affinePointsTarget d 𝔸 (e (y * y'))) =
        G.affinePointsTarget q 𝔸 (D.affinePointsTarget d 𝔸 (e y)) *
          G.affinePointsTarget q 𝔸 (D.affinePointsTarget d 𝔸 (e y')) := by
    intro y y'
    rw [hwd (e (y * y')) (e y * e y') (by rw [he, map_mul, map_mul, he, he]), map_mul,
      map_mul]
  refine ⟨⟨⟨fun y => G.affinePointsTarget q 𝔸 (D.affinePointsTarget d 𝔸 (e y)), h1⟩, h2⟩,
    ?_, ?_⟩
  · intro σ y
    change G.affinePointsTarget q 𝔸 (D.affinePointsTarget d 𝔸 (e (σ • y))) =
      σ • G.affinePointsTarget q 𝔸 (D.affinePointsTarget d 𝔸 (e y))
    rw [hwd (e (σ • y)) (σ • e y)
        (by rw [he, affinePointsTarget_smul, affinePointsTarget_smul, he]),
      affinePointsTarget_smul, affinePointsTarget_smul]
  · intro y
    change Gbar.affinePointsTarget a 𝔸
      (G.affinePointsTarget q 𝔸 (D.affinePointsTarget d 𝔸 (e y))) = y
    rw [affinePointsTarget_comp_apply', he]

/-- The map `H¹(Γ, Ḡ) → H¹(Γ, G_ad)` on locally constant classes is surjective. -/
theorem derivedCentre_second_surjective [IsAlgClosed K] (hG : IsConnectedReductive G)
    (hd : IsDerivedSubgroup d) (hz : IsSchemeTheoreticCenter zd) (hp : IsAdjointQuotient (q ≫ a))
    (hker : ∀ g : G.affinePoints 𝔸,
      G.affinePointsTarget q 𝔸 g = 1 ↔ g ∈ pointSubgroup K (zd ≫ d)) :
    Function.Surjective (LocalDuality.mapContinuousH1 (Gbar.affinePointsTarget a 𝔸)
      (affinePointsTarget_smul a) : StableOrbit.LocallyConstantH1 (K ≃ₐ[F] K)
        (Gbar.affinePoints 𝔸) → StableOrbit.LocallyConstantH1 (K ≃ₐ[F] K)
          (Gad.affinePoints 𝔸)) := by
  obtain ⟨s, hs, hfs⟩ := exists_adjoint_section hG hd hz hp hker
  exact LocalDuality.mapContinuousH1_surjective_of_section _ _ s hs hfs

/-- An equivariant homomorphism that kills the kernel of an equivariant surjection descends to
an equivariant homomorphism on its target. -/
theorem exists_equivariant_descend {Γ : Type*} {A Q R : Type*} [Group A] [Group Q] [Group R]
    [SMul Γ A] [SMul Γ Q] [SMul Γ R] (ψ : A →* Q) (hψ : Function.Surjective ψ)
    (hψσ : ∀ (σ : Γ) g, ψ (σ • g) = σ • ψ g) (ρ : A →* R)
    (hρσ : ∀ (σ : Γ) g, ρ (σ • g) = σ • ρ g) (h : ∀ g, ψ g = 1 → ρ g = 1) :
    ∃ ρ' : Q →* R, (∀ g, ρ' (ψ g) = ρ g) ∧ ∀ (σ : Γ) x, ρ' (σ • x) = σ • ρ' x := by
  have hwd : ∀ g g', ψ g = ψ g' → ρ g = ρ g' := by
    intro g g' hg
    have := h (g⁻¹ * g') (by rw [map_mul, map_inv, hg, inv_mul_cancel])
    rw [map_mul, map_inv] at this
    exact inv_mul_eq_one.mp this
  let t := Function.surjInv hψ
  have ht : ∀ x, ψ (t x) = x := Function.surjInv_eq hψ
  have h1 : ρ (t 1) = 1 := by rw [hwd (t 1) 1 (by rw [ht, map_one]), map_one]
  have h2 : ∀ x y, ρ (t (x * y)) = ρ (t x) * ρ (t y) := by
    intro x y
    rw [hwd (t (x * y)) (t x * t y) (by rw [ht, map_mul, ht, ht]), map_mul]
  refine ⟨⟨⟨fun x => ρ (t x), h1⟩, h2⟩, fun g => hwd _ _ (ht _), fun σ x => ?_⟩
  change ρ (t (σ • x)) = σ • ρ (t x)
  rw [hwd (t (σ • x)) (σ • t x) (by rw [ht, hψσ, ht]), hρσ]

open scoped _root_.Topology in
/-- A locally constant function on the Galois group of `K/F` taking the value `1` at the
identity takes the value `1` on the fixing subgroup of a finite intermediate field. -/
theorem exists_finite_fixing_of_isLocallyConstant {X : Type*} [One X]
    (c : (K ≃ₐ[F] K) → X) (hc : IsLocallyConstant c) (h1 : c 1 = 1) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ ∀ σ ∈ E.fixingSubgroup, c σ = 1 := by
  have hopen : {σ | c σ = 1} ∈ 𝓝 (1 : K ≃ₐ[F] K) :=
    (hc.isOpen_fiber 1).mem_nhds h1
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff F K _).mp hopen
  exact ⟨E, hE, fun σ hσ => hsub hσ⟩

/-- When `G` has a split maximal torus, every locally constant cocycle with values in the kernel
of `Ḡ(K) → G_ad(K)` is the coboundary of a point of that kernel: the cocenter `G/G_der` is a
split torus, the kernel embeds into its `K`-points, and split tori satisfy Hilbert's
Theorem 90. -/
theorem adjoint_kernel_coboundary [IsAlgClosed K] [IsGalois F K] (hG : IsConnectedReductive G)
    (hd : IsDerivedSubgroup d) (hz : IsSchemeTheoreticCenter zd) (hp : IsAdjointQuotient (q ≫ a))
    (hq : Function.Surjective (G.affinePointsTarget q 𝔸))
    (hker : ∀ g : G.affinePoints 𝔸,
      G.affinePointsTarget q 𝔸 g = 1 ↔ g ∈ pointSubgroup K (zd ≫ d))
    (hsplit : HasSplitMaximalTorus G)
    (u : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (Gbar.affinePoints 𝔸))
    (hu : IsLocallyConstant u.val) (hua : ∀ σ, Gbar.affinePointsTarget a 𝔸 (u.val σ) = 1) :
    ∃ b, Gbar.affinePointsTarget a 𝔸 b = 1 ∧ ∀ σ, u.val σ = b⁻¹ * σ • b := by
  obtain ⟨T, i, hTs, hTi⟩ := hsplit
  obtain ⟨D', r, hDa, hr, -, hD'⟩ := cocenterQuotientExistence F G D d hG hd
  have hD's : IsSplitTorus D'.toGrp := by
    have h := (hD' T i hTi F (IsSplitTorus.baseChange _ hTs)).1
    have hb : GaloisPointComparison.baseMap F F = 𝟙 _ := by
      simp [GaloisPointComparison.baseMap]
    rw [GaloisPointComparison.baseChanged, hb] at h
    exact IsSplitTorus.of_iso (GroupScheme.baseChangeIdIso D'.toGrp).symm h
  -- points of the derived subgroup are exactly the points killed by `r`
  have hrker : ∀ g : G.affinePoints 𝔸, G.affinePointsTarget r 𝔸 g = 1 ↔
      ∃ e, D.affinePointsTarget d 𝔸 e = g := by
    intro g
    change g ≫ r.hom.hom = 1 ↔ _
    rw [← mem_range_kernelι_iff, hr.2.2.2, SubgroupFunctor.mem_range]
    rfl
  have hr1 : ∀ g, G.affinePointsTarget q 𝔸 g = 1 → G.affinePointsTarget r 𝔸 g = 1 := by
    intro g hg
    obtain ⟨x, rfl⟩ := (hker g).mp hg
    refine (hrker _).mpr ⟨Zd.affinePointsTarget zd 𝔸 x, ?_⟩
    simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  obtain ⟨rb, hrb, hrbσ⟩ := exists_equivariant_descend (G.affinePointsTarget q 𝔸) hq
    (affinePointsTarget_smul q) (G.affinePointsTarget r 𝔸) (affinePointsTarget_smul r) hr1
  -- `rb` is injective on the kernel of `a`
  have hinj : ∀ x y : Gbar.affinePoints 𝔸, Gbar.affinePointsTarget a 𝔸 x = 1 →
      Gbar.affinePointsTarget a 𝔸 y = 1 → rb x = rb y → x = y := by
    intro x y hx hy hxy
    obtain ⟨g, hg⟩ := hq (x⁻¹ * y)
    have hpg : G.affinePointsTarget (q ≫ a) 𝔸 g = 1 := by
      rw [← affinePointsTarget_comp_apply', hg, map_mul, map_inv, hx, hy, inv_one, one_mul]
    have hrg : G.affinePointsTarget r 𝔸 g = 1 := by
      rw [← hrb, hg, map_mul, map_inv, hxy, inv_mul_cancel]
    obtain ⟨e, rfl⟩ := (hrker g).mp hrg
    have hqg := (hker _).mpr (derived_mem_pointSubgroup_of_adjoint hG hd hz hp e hpg)
    rw [hg] at hqg
    exact inv_mul_eq_one.mp hqg
  -- the image cocycle in the split torus
  let v : (K ≃ₐ[F] K) → GroupScheme.affinePoints D'.toGrp 𝔸 := fun σ => rb (u.val σ)
  have hv : ∀ σ τ, v (σ * τ) = v σ * GaloisPoint.conjugate F K D'.toGrp σ (v τ) := by
    intro σ τ
    change rb (u.val (σ * τ)) = rb (u.val σ) * σ • rb (u.val τ)
    rw [u.property, map_mul, hrbσ]
  have hu1 : u.val 1 = 1 := by
    have h := u.property 1 1
    rw [one_mul, one_smul] at h
    exact (mul_eq_left.mp h.symm)
  obtain ⟨E, hE, hEv⟩ := exists_finite_fixing_of_isLocallyConstant v (hu.comp rb)
    (by change rb (u.val 1) = 1; rw [hu1, map_one])
  have : IsAffine D'.toGrp.X.left := hDa
  obtain ⟨t, ht⟩ := TorusH1.split_coboundary_of_finite D'.toGrp hD's v hv ⟨E, hE, hEv⟩
  -- lift `t` to a central point of `G`
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Surjective r.hom.hom.left := hr.2.1
  have : LocallyOfFinitePresentation r.hom.hom.left := hr.2.2.1
  obtain ⟨g, rfl⟩ := affinePointsTarget_surjective_of_isAlgClosed K r t
  obtain ⟨c, e, hc, rfl⟩ := hG.exists_central_mul_derived hd K g
  have hre : G.affinePointsTarget r 𝔸 (D.affinePointsTarget d 𝔸 e) = 1 := (hrker _).mpr ⟨e, rfl⟩
  have hac : Gbar.affinePointsTarget a 𝔸 (G.affinePointsTarget q 𝔸 c) = 1 := by
    rw [affinePointsTarget_comp_apply']
    exact (hp.mem_center_iff c).mp hc
  refine ⟨G.affinePointsTarget q 𝔸 c, hac, fun σ => hinj _ _ (hua σ) ?_ ?_⟩
  · rw [map_mul, map_inv, affinePointsTarget_smul, hac, smul_one, inv_one, one_mul]
  · rw [map_mul, map_inv, hrbσ, hrb]
    have := ht σ
    rw [map_mul, hre, mul_one] at this
    exact this

/-- When `G` has a split maximal torus, the map `H¹(Γ, Ḡ) → H¹(Γ, G_ad)` on locally constant
classes is injective. -/
theorem derivedCentre_second_injective [IsAlgClosed K] [IsGalois F K]
    (hG : IsConnectedReductive G) (hd : IsDerivedSubgroup d) (hz : IsSchemeTheoreticCenter zd)
    (hp : IsAdjointQuotient (q ≫ a)) (hq : Function.Surjective (G.affinePointsTarget q 𝔸))
    (hker : ∀ g : G.affinePoints 𝔸,
      G.affinePointsTarget q 𝔸 g = 1 ↔ g ∈ pointSubgroup K (zd ≫ d))
    (hsplit : HasSplitMaximalTorus G) :
    Function.Injective (LocalDuality.mapContinuousH1 (Gbar.affinePointsTarget a 𝔸)
      (affinePointsTarget_smul a) : StableOrbit.LocallyConstantH1 (K ≃ₐ[F] K)
        (Gbar.affinePoints 𝔸) → StableOrbit.LocallyConstantH1 (K ≃ₐ[F] K)
          (Gad.affinePoints 𝔸)) := by
  obtain ⟨s, hs, hfs⟩ := exists_adjoint_section hG hd hz hp hker
  exact LocalDuality.mapContinuousH1_injective_of_section _ _ s hs hfs
    (adjoint_kernel_commute hp hq)
    (adjoint_kernel_coboundary hG hd hz hp hq hker hsplit)

end Langlands.Endoscopy.Rigid
