import Langlands.Endoscopy.Weighted.DiagramUnramifiedSplitting
import Langlands.Endoscopy.Weighted.DiagramToralTransportProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof

/-! # Geometric torus representatives for the three summands of the inverse: proof -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison DiagramReferenceCoordinates

namespace DiagramUnramifiedSplittingProof

set_option backward.isDefEq.respectTransparency false

/-- A lattice isomorphism between the cocharacters of two split tori over a field is
induced by an isomorphism of the tori. -/
theorem exists_iso_of_cocharacterEquiv {K : Type} [Field K]
    {A C : CommGroupScheme (Spec (CommRingCat.of K))}
    (hA : IsSplitTorus A.toGrp) (hC : IsSplitTorus C.toGrp)
    (e : cocharacterLattice A ≃ₗ[ℤ] cocharacterLattice C) :
    ∃ d : A ≅ C, ∀ l, l ≫ d.hom = e l := by
  obtain ⟨f, hf⟩ := hA.exists_hom_of_cocharacterMap e.toLinearMap
  obtain ⟨j, hj⟩ := hC.exists_hom_of_cocharacterMap e.symm.toLinearMap
  refine ⟨⟨f, j, ?_, ?_⟩, hf⟩
  · apply hA.hom_ext_of_cocharacters_over_field
    intro l
    rw [← Category.assoc, hf, hj, Category.comp_id]
    exact e.symm_apply_apply l
  · apply hC.hom_ext_of_cocharacters_over_field
    intro l
    rw [← Category.assoc, hj, hf, Category.comp_id]
    exact e.apply_symm_apply l

universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε}

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

variable {m a h b g : DiagramPinned F (SeparableClosure F)} {L : DiagramLieData m a h b g}
  {C : DiagramReferenceCoordinates D L.D m.datum}

/-- The quotient torus splits over the separable closure. -/
theorem isSplit_B (Q : DiagramUnramified O ε) : IsSplitTorus ((𝕋).obj Q.pair.B).toGrp :=
  GaloisPinningData.isSplitTorus_separableClosure Q.pair.B Q.pair.maxB.1

/-- The neutral fixed torus splits over the separable closure. -/
theorem isSplit_W (Q : DiagramUnramified O ε) : IsSplitTorus ((𝕋).obj Q.torus.W).toGrp :=
  GaloisPinningData.isSplitTorus_separableClosure Q.torus.W Q.torus.maximal.1

/-- The charts exist when the twist of the reference coordinates is that of `L.T`. -/
theorem nonempty_charts (P : C.Comparison Q) (hθ : C.θ = L.T.θ) :
    Nonempty (DiagramUnramifiedCharts Q L C) := by
  let e₁ := (LinearEquiv.ofBijective (C.endoscopic Q) P.bijective).symm
  obtain ⟨d₁, hd₁⟩ := exists_iso_of_cocharacterEquiv
    (A := m.pin.toSplitPinning.torus) (C := (𝕋).obj Q.pair.B) m.pin.isSplitTorus (isSplit_B Q) e₁
  have hrange : LinearMap.range L.C.g = LinearMap.range (C.fixed Q) := by
    ext x
    rw [L.C.fixed, P.image, hθ]
  let e₂ : g.datum.Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj Q.torus.W) :=
    ((LinearEquiv.ofInjective L.C.g L.C.inj_g).trans (LinearEquiv.ofEq _ _ hrange)).trans
      (LinearEquiv.ofInjective (C.fixed Q) P.injective).symm
  obtain ⟨d₂, hd₂⟩ := exists_iso_of_cocharacterEquiv
    (A := g.pin.toSplitPinning.torus) (C := (𝕋).obj Q.torus.W) g.pin.isSplitTorus (isSplit_W Q) e₂
  refine ⟨⟨d₁, d₂, fun u => ?_, fun u => ?_⟩⟩
  · rw [hd₁ u]
    exact (LinearEquiv.ofBijective (C.endoscopic Q) P.bijective).apply_symm_apply u
  · rw [hd₂ u]
    have := congrArg Subtype.val
      ((LinearEquiv.ofInjective (C.fixed Q) P.injective).apply_symm_apply
        ((LinearEquiv.ofEq _ _ hrange) (LinearEquiv.ofInjective L.C.g L.C.inj_g u)))
    exact this

/-- The character–cocharacter pairing turns precomposition of a character into
postcomposition of a cocharacter. -/
theorem latticePairing_comp {K : Type} [Field K]
    {T T' : CommGroupScheme (Spec (CommRingCat.of K))} (f : T ⟶ T')
    (χ : characterLattice T') (ν : cocharacterLattice T) :
    latticePairing T (f ≫ χ) ν = latticePairing T' χ (ν ≫ f) := by
  simp only [latticePairing, LinearMap.mk₂_apply, Category.assoc]

/-- Evaluation of the scalar-extended pairing along a lattice map `e`, for characters
`ψ` and `χ` with `⟨ψ, l⟩ = ⟨χ, e l⟩`. -/
theorem toralPoint_map {K : Type} [Field K] (D D' : Nonstandard.BasedDatum.{0,0,0})
    (e : D.Y →ₗ[ℤ] D'.Y) (x : K ⊗[ℤ] D.Y) (χ : D'.X) (ψ : D.X)
    (h : ∀ l, D.datum.toLinearMap ψ l = D'.datum.toLinearMap χ (e l)) :
    diagramToralPoint D K x ψ = diagramToralPoint D' K (e.baseChange K x) χ := by
  induction x using TensorProduct.inductionOn with
  | tmul c l =>
    rw [LinearMap.baseChange_tmul, DiagramLieCoverLattice.toral_tmul,
      DiagramLieCoverLattice.toral_tmul, h]
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx']

/-- Postcomposition with the identity on dual-number kernels. -/
theorem targetMap_id {R : CommRingCat} {G : GroupScheme (Spec R)} (A : Type) [CommRing A]
    [Algebra R A] (t : lieKernel G A) : Lie.targetMap (𝟙 G) A t = t :=
  Subtype.ext (Category.comp_id _)

attribute [local instance] affineSource affineTarget affineFixed
  DiagramUnramifiedCharts.affineEndo DiagramUnramifiedCharts.affineGroup

open StableToralClassProof DiagramToralTransportProof

/-- The source torus is maximal. -/
theorem isMaximal_source (U : DiagramUnramifiedCharts Q L C) : IsMaximalTorus U.source := by
  have : Smooth Q.pair.E.X.hom := Q.pair.redE.smooth
  have hb0 := Q.pair.splitB.1
  have hb := (maximalTorusBaseChange F Ω Q.pair.E Q.pair.B Q.pair.b hb0.1 hb0.2.1).1 hb0
  exact IsMaximalTorus.iso_comp (TransferFactor.ConjugatingIsoRoots.groupIso U.first) hb

/-- The target torus is maximal. -/
theorem isMaximal_target (U : DiagramUnramifiedCharts Q L C) : IsMaximalTorus U.target := by
  have : Smooth Q.point.twist.D.X.hom := Q.point.red.smooth
  have : IsAffineHom Q.point.twist.D.X.hom := Q.point.red.isAffineHom
  have ha0 := Q.torus.maximal
  have ha := (maximalTorusBaseChange F Ω Q.point.twist.D Q.torus.W Q.torus.a ha0.1 ha0.2.1).1 ha0
  exact IsMaximalTorus.iso_comp (TransferFactor.ConjugatingIsoRoots.groupIso U.second) ha

/-- The tangent vector `R.tangent v` pulled back along the first chart has the toral
coordinates of the source point. -/
theorem exists_firstPoint (U : DiagramUnramifiedCharts Q L C) {P : C.Comparison Q}
    (R : Differential P) (x : Ω ⊗[ℤ] a.datum.Y) (y : DiagramCenter Ω m.datum) :
    ∃ t : lieKernel m.pin.toSplitPinning.torus.toGrp Ω,
      (∀ χ, (Lie.characterValue χ t.val : DualNumber Ω).snd = L.sourcePoint x y χ) ∧
      Lie.targetMap (CommGroupScheme.groupHom U.first.hom) Ω t =
        (Lie.kernelBaseChangeEquiv F Ω Q.pair.B.toGrp Ω).symm
          (R.tangent (diagramFirstCoordinates Ω L.T (x, y))).toMul := by
  let w : lieKernel ((𝕋).obj Q.pair.B).toGrp Ω :=
    (Lie.kernelBaseChangeEquiv F Ω Q.pair.B.toGrp Ω).symm
      (R.tangent (diagramFirstCoordinates Ω L.T (x, y))).toMul
  refine ⟨Lie.targetMap (CommGroupScheme.groupHom U.first.inv) Ω w, fun χ => ?_, ?_⟩
  · change (Lie.characterValue χ
      (w.val ≫ (CommGroupScheme.groupHom U.first.inv).hom.hom) : DualNumber Ω).snd = _
    rw [← Lie.characterValue_comp]
    have hev := R.evalB (diagramFirstCoordinates Ω L.T (x, y))
      (R.endoChar.symm (U.first.inv ≫ χ))
    rw [AddEquiv.apply_symm_apply] at hev
    refine hev.trans ?_
    have hmap := toralPoint_map (K := Ω) m.datum m.datum LinearMap.id
      (diagramFirstCoordinates Ω L.T (x, y)) χ (R.endoChar.symm (U.first.inv ≫ χ)) fun l => by
        have hp := R.pairB (R.endoChar.symm (U.first.inv ≫ χ)) (l ≫ U.first.hom)
        rw [AddEquiv.apply_symm_apply, U.first_eq, latticePairing_comp] at hp
        rw [← hp, LinearMap.id_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        change _ = m.pin.rootDatum.toLinearMap χ l
        rw [m.pin.isRootDatum.1]
        rfl
    rw [LinearMap.baseChange_id, LinearMap.id_apply] at hmap
    exact hmap
  · rw [← targetMap_comp]
    rw [show CommGroupScheme.groupHom U.first.inv ≫ CommGroupScheme.groupHom U.first.hom =
      𝟙 _ from (TransferFactor.ConjugatingIsoRoots.groupIso U.first).inv_hom_id]
    exact targetMap_id Ω w

/-- The geometric source image is the single vector `sourceVector`. -/
theorem source_image (U : DiagramUnramifiedCharts Q L C) {P : C.Comparison Q}
    (R : Differential P) (x : Ω ⊗[ℤ] a.datum.Y) (y : DiagramCenter Ω m.datum) :
    diagramTorusImages m U.source (L.sourcePoint x y) =
      {DiagramUnramifiedCharts.sourceVector (L := L) R x y} := by
  obtain ⟨t₁, ht₁, hw⟩ := exists_firstPoint U R x y
  have himage : Additive.ofMul (Lie.kernelBaseChangeEquiv F Ω _ Ω
      (Lie.targetMap U.source Ω t₁)) = DiagramUnramifiedCharts.sourceVector (L := L) R x y := by
    rw [DiagramUnramifiedCharts.source, targetMap_comp, hw]
    exact congrArg Additive.ofMul ((Lie.kernelBaseChangeEquiv_target Q.pair.b
      ((Lie.kernelBaseChangeEquiv F Ω Q.pair.B.toGrp Ω).symm
        (R.tangent (diagramFirstCoordinates Ω L.T (x, y))).toMul)).trans
      (congrArg (Lie.targetMap Q.pair.b Ω) (MulEquiv.apply_symm_apply _ _)))
  ext Z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htt : t = t₁ := coord_injective m.pin.isSplitTorus fun χ => (ht χ).trans (ht₁ χ).symm
    subst htt
    exact himage
  · rintro rfl
    exact ⟨t₁, ht₁, himage⟩

/-- The map from the neutral fixed torus to the quotient torus over the separable closure,
as a homomorphism of commutative group schemes. -/
def quotientHom (Q : DiagramUnramified O ε) : (𝕋).obj Q.torus.W ⟶ (𝕋).obj Q.pair.B :=
  Additive.ofMul ((𝔹).map (Q.torus.w ≫ Q.pair.π) :
    ((𝕋).obj Q.torus.W).toGrp ⟶ ((𝕋).obj Q.pair.B).toGrp)

/-- Through the two charts, the quotient map induces `π ∘ g` on cocharacters. -/
theorem chart_lattice (U : DiagramUnramifiedCharts Q L C) (P : C.Comparison Q)
    (hπ : C.projection = L.T.π) (l : g.datum.Y) :
    (l ≫ U.second.hom ≫ quotientHom Q ≫ U.first.inv : m.datum.Y) = L.T.π (L.C.g l) := by
  have h1 := P.square (l ≫ U.second.hom)
  rw [U.second_eq, hπ] at h1
  rw [h1]
  refine (U.first_eq _).symm.trans (congrArg (C.endoscopic Q) ?_)
  change (l ≫ U.second.hom ≫ quotientHom Q ≫ U.first.inv) ≫ U.first.hom =
    (l ≫ U.second.hom) ≫ quotientHom Q
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- A homomorphism of the split tori inducing `π ∘ g` on cocharacters carries the point
with the toral coordinates of the second point to the point with those of the source
point. -/
theorem targetMap_eq_of_lattice (s z) (hs : IsDiagramSplitting Ω L.C s z)
    (x : Ω ⊗[ℤ] a.datum.Y) (y : DiagramCenter Ω m.datum)
    (φ : g.pin.toSplitPinning.torus ⟶ m.pin.toSplitPinning.torus)
    (hlat : ∀ l : g.datum.Y, (l ≫ φ : m.datum.Y) = L.T.π (L.C.g l))
    {t₁ : lieKernel m.pin.toSplitPinning.torus.toGrp Ω}
    (ht₁ : ∀ χ, (Lie.characterValue χ t₁.val : DualNumber Ω).snd = L.sourcePoint x y χ)
    {t₂ : lieKernel g.pin.toSplitPinning.torus.toGrp Ω}
    (ht₂ : ∀ χ, coord t₂ χ =
      diagramToralPoint g.datum Ω (diagramSecondCoordinates Ω L.C (s x, z y)) χ) :
    Lie.targetMap (CommGroupScheme.groupHom φ) Ω t₂ = t₁ :=
  coord_injective m.pin.isSplitTorus fun χ => by
    refine Eq.trans ?_ (ht₁ χ).symm
    change (Lie.characterValue χ
      (t₂.val ≫ (CommGroupScheme.groupHom φ).hom.hom) : DualNumber Ω).snd = _
    rw [← Lie.characterValue_comp]
    refine (ht₂ (φ ≫ χ)).trans ?_
    rw [toralPoint_map g.datum m.datum (L.T.π.toIntLinearMap ∘ₗ L.C.g) _ χ (φ ≫ χ)
      fun l => by
        change g.pin.rootDatum.toLinearMap (φ ≫ χ) l =
          m.pin.rootDatum.toLinearMap χ (L.T.π (L.C.g l))
        rw [g.pin.isRootDatum.1, m.pin.isRootDatum.1, latticePairing_comp, ← hlat]
        rfl]
    rw [LinearMap.baseChange_comp, LinearMap.comp_apply, hs x y]
    rfl

/-- The inverse differential is determined by the forward map `w ≫ π`. -/
theorem inverse_eq_of_forward {P : C.Comparison Q} (R : Differential P)
    (τ : lieKernel Q.torus.W.toGrp Ω) (Y : Additive (lieKernel Q.pair.B.toGrp Ω))
    (h : Additive.ofMul (Lie.targetMap (Q.torus.w ≫ Q.pair.π) Ω τ) = Y) :
    Additive.ofMul τ = R.inverse Y := by
  refine (LinearEquiv.symm_apply_eq R.inverse).mp ?_
  exact (LinearMap.congr_fun R.forward (Additive.ofMul τ)).trans h

/-- A point of the target torus with the toral coordinates of the second point; its image
in the neutral fixed torus is the inverse differential of `R.tangent v`. -/
theorem exists_secondPoint (U : DiagramUnramifiedCharts Q L C) {P : C.Comparison Q}
    (R : Differential P) (hπ : C.projection = L.T.π) (s z) (hs : IsDiagramSplitting Ω L.C s z)
    (x : Ω ⊗[ℤ] a.datum.Y) (y : DiagramCenter Ω m.datum) :
    ∃ t : lieKernel g.pin.toSplitPinning.torus.toGrp Ω,
      (∀ χ, coord t χ =
        diagramToralPoint g.datum Ω (diagramSecondCoordinates Ω L.C (s x, z y)) χ) ∧
      Additive.ofMul (Lie.kernelBaseChangeEquiv F Ω Q.torus.W.toGrp Ω
        (Lie.targetMap (CommGroupScheme.groupHom U.second.hom) Ω t)) =
          R.inverse (R.tangent (diagramFirstCoordinates Ω L.T (x, y))) := by
  obtain ⟨t₁, ht₁, hw⟩ := exists_firstPoint U R x y
  obtain ⟨t₂, ht₂⟩ :=
    exists_coord g.pin (diagramToralPoint g.datum Ω (diagramSecondCoordinates Ω L.C (s x, z y)))
  refine ⟨t₂, ht₂, ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : g.pin.toSplitPinning.torus ⟶ m.pin.toSplitPinning.torus,
      φ = U.second.hom ≫ quotientHom Q ≫ U.first.inv := ⟨_, rfl⟩
  have ht₁₂ : Lie.targetMap (CommGroupScheme.groupHom φ) Ω t₂ = t₁ :=
    targetMap_eq_of_lattice s z hs x y φ (fun l => by rw [hφ]; exact chart_lattice U P hπ l)
      ht₁ ht₂
  have hfg : CommGroupScheme.groupHom U.second.hom ≫ CommGroupScheme.groupHom (quotientHom Q) =
      CommGroupScheme.groupHom φ ≫ CommGroupScheme.groupHom U.first.hom := by
    have hφq : U.second.hom ≫ quotientHom Q = φ ≫ U.first.hom := by
      rw [hφ, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact congrArg CommGroupScheme.groupHom hφq
  have hkey : Lie.targetMap ((𝔹).map (Q.torus.w ≫ Q.pair.π)) Ω
      (Lie.targetMap (CommGroupScheme.groupHom U.second.hom) Ω t₂) =
        Lie.targetMap (CommGroupScheme.groupHom U.first.hom) Ω t₁ := by
    rw [← ht₁₂]
    exact (targetMap_comp (CommGroupScheme.groupHom U.second.hom)
      (CommGroupScheme.groupHom (quotientHom Q)) Ω t₂).symm.trans
        ((congrArg (fun f => Lie.targetMap f Ω t₂) hfg).trans
          (targetMap_comp (CommGroupScheme.groupHom φ) (CommGroupScheme.groupHom U.first.hom)
            Ω t₂))
  have he : Lie.kernelBaseChangeEquiv F Ω Q.pair.B.toGrp Ω
      (Lie.targetMap (CommGroupScheme.groupHom U.first.hom) Ω t₁) =
        (R.tangent (diagramFirstCoordinates Ω L.T (x, y))).toMul := by
    rw [hw, MulEquiv.apply_symm_apply]
  refine inverse_eq_of_forward R _ _ ?_
  have hc := (Lie.kernelBaseChangeEquiv_target (K := Ω) (A := Ω) (Q.torus.w ≫ Q.pair.π)
    (Lie.targetMap (CommGroupScheme.groupHom U.second.hom) Ω t₂ :
      lieKernel ((𝔹).obj Q.torus.W.toGrp) Ω)).symm
  exact congrArg Additive.ofMul
    (hc.trans ((congrArg (Lie.kernelBaseChangeEquiv F Ω Q.pair.B.toGrp Ω) hkey).trans he))

/-- The geometric target image is the single vector `targetVector`. -/
theorem target_image (U : DiagramUnramifiedCharts Q L C) {P : C.Comparison Q}
    (R : Differential P) (hπ : C.projection = L.T.π) (s z) (hs : IsDiagramSplitting Ω L.C s z)
    (x : Ω ⊗[ℤ] a.datum.Y) (y : DiagramCenter Ω m.datum) :
    diagramTorusImages g (U.target ≫ (𝔹).map Q.point.twist.i)
      (diagramToralPoint g.datum Ω (diagramSecondCoordinates Ω L.C (s x, z y))) =
        {DiagramUnramifiedCharts.targetVector (L := L) R x y} := by
  obtain ⟨t₂, ht₂, hτ⟩ := exists_secondPoint U R hπ s z hs x y
  have hT : U.target ≫ (𝔹).map Q.point.twist.i =
      CommGroupScheme.groupHom U.second.hom ≫ (𝔹).map (Q.torus.w ≫ Q.pair.s) :=
    (Category.assoc (CommGroupScheme.groupHom U.second.hom) ((𝔹).map Q.torus.a)
      ((𝔹).map Q.point.twist.i)).trans
      (congrArg (CommGroupScheme.groupHom U.second.hom ≫ ·)
        (((𝔹).map_comp Q.torus.a Q.point.twist.i).symm.trans
          (congrArg (𝔹).map Q.torus.square)))
  have himage : Additive.ofMul (Lie.kernelBaseChangeEquiv F Ω _ Ω
      (Lie.targetMap (U.target ≫ (𝔹).map Q.point.twist.i) Ω t₂)) =
        DiagramUnramifiedCharts.targetVector (L := L) R x y := by
    rw [hT, DiagramUnramifiedCharts.targetVector, ← hτ]
    have hc := Lie.kernelBaseChangeEquiv_target (K := Ω) (A := Ω) (Q.torus.w ≫ Q.pair.s)
      (Lie.targetMap (CommGroupScheme.groupHom U.second.hom) Ω t₂ :
        lieKernel ((𝔹).obj Q.torus.W.toGrp) Ω)
    exact congrArg Additive.ofMul ((congrArg (Lie.kernelBaseChangeEquiv F Ω D.G Ω)
      (targetMap_comp (CommGroupScheme.groupHom U.second.hom) ((𝔹).map (Q.torus.w ≫ Q.pair.s))
        Ω t₂)).trans hc)
  ext Z
  constructor
  · rintro ⟨t, ht, rfl⟩
    have htt : t = t₂ := coord_injective g.pin.isSplitTorus fun χ => (ht χ).trans (ht₂ χ).symm
    subst htt
    exact himage
  · rintro rfl
    exact ⟨t₂, ht₂, himage⟩

/-- Every pair of charts realizes the splitting. -/
theorem realizes (U : DiagramUnramifiedCharts Q L C) {P : C.Comparison Q} (R : Differential P)
    (hπ : C.projection = L.T.π) : U.Realizes R := by
  unfold DiagramUnramifiedCharts.Realizes
  exact ⟨isMaximal_source U, isMaximal_target U, fun s z hs x y =>
    ⟨source_image U R x y, target_image U R hπ s z hs x y⟩⟩

end DiagramUnramifiedSplittingProof

open DiagramUnramifiedSplittingProof in
/-- Under agreement of the twist and projection, the geometric charts exist and realize
the full splitting of the Lie parameter. -/
theorem diagramUnramifiedSplitting : DiagramUnramifiedSplittingStatement.{v} := by
  intro F _ _ _ _ _ D Z X B O ε Q m a h b g L C P R hθ hπ
  exact ⟨nonempty_charts P hθ, fun U => realizes U R hπ⟩

end Langlands.Endoscopy.Weighted
