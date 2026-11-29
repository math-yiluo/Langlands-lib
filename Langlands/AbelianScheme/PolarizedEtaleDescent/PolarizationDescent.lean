import Langlands.AbelianScheme.PolarizedAbelianSchemeEtaleDescentStatement
import Langlands.AbelianScheme.PolarizedFiniteLevel.EtaleLocality
import Langlands.AbelianScheme.PolarizedFiniteLevel.ZariskiGluingPolarization
import Langlands.AbelianScheme.PolarizedFiniteLevel.PullbackCoherence
import Langlands.GroupScheme.Descent.EtaleHomDescent

/-! # Descent of a polarization along a surjective étale map -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.PolarizedEtaleDescent

open PolarizedFiniteLevel Langlands.GroupScheme.Descent

section Transport

variable (P : Prerequisites.{u}) {S T : Scheme.{u}}

/-- Transport of a dual-valued map along two isomorphisms is transport along their
composite. -/
theorem transportMap_transportMap {A B C : AbelianScheme S} (e : A ≅ B) (e' : B ≅ C)
    (WA : DualWitness A) (WB : DualWitness B) (WC : DualWitness C) (lam : C ⟶ WC.dual P) :
    DualWitness.transportMap P e WA WB (DualWitness.transportMap P e' WB WC lam) =
      DualWitness.transportMap P (e ≪≫ e') WA WC lam := by
  simp only [DualWitness.transportMap, Iso.trans_hom, Category.assoc,
    DualWitness.map_comp P WA WB WC]

/-- Pullback of a transported dual-valued map is transport of the pulled-back map. -/
theorem pullbackMap_transportMap {A B : AbelianScheme S} (e : A ≅ B) (WA : DualWitness A)
    (WB : DualWitness B) (c : T ⟶ S) (WA' : DualWitness ((baseChange c).obj A))
    (WB' : DualWitness ((baseChange c).obj B)) (lam : B ⟶ WB.dual P) :
    WA.pullbackMap P c WA' (DualWitness.transportMap P e WA WB lam) =
      DualWitness.transportMap P ((baseChange c).mapIso e) WA' WB'
        (WB.pullbackMap P c WB' lam) := by
  simp only [DualWitness.pullbackMap, DualWitness.transportMap, Functor.map_comp,
    Category.assoc, Functor.mapIso_hom]
  rw [DualWitness.baseChangeIso_naturality P WA WB c WA' WB' e.hom]

/-- The scheme map of a base-changed homomorphism, followed by the first projection. -/
theorem hom_baseChangeMap_fst {Z Y : AbelianScheme S} (t : T ⟶ S) (φ : Z ⟶ Y) :
    hom ((baseChange t).map φ) ≫ pullback.fst Y.X.hom t = pullback.fst Z.X.hom t ≫ hom φ := by
  change ((Over.pullback t).map (groupHom φ).hom.hom).left ≫ _ = _
  simp

end Transport

section Descent

variable {P : Prerequisites.{u}} {B U : Scheme.{u}} {p : U ⟶ B} {A : AbelianScheme U}
  {W : DualWitness A} {lam : A ⟶ W.dual P} {D : Datum p A.toGrp} {A₀ : AbelianScheme B}
  (e : (baseChange p).obj A₀ ≅ A) (V : DualWitness A₀)

/-- The given polarization transported to the base change of the descended abelian scheme. -/
abbrev upstairsMap : (baseChange p).obj A₀ ⟶ (V.pullback P p).dual P :=
  DualWitness.transportMap P e (V.pullback P p) W lam

/-- The canonical comparison of the two pullbacks of the base change of `A₀` to the overlap,
as an isomorphism of abelian schemes. -/
abbrev canonicalIso (A₀ : AbelianScheme B) :
    (baseChange (fst p)).obj ((baseChange p).obj A₀) ≅
      (baseChange (snd p)).obj ((baseChange p).obj A₀) :=
  ofGrpIso (canonicalOverlap p A₀.toGrp)

include e in
/-- The two transports of the upstairs map to the dual over the overlap, through the first
and through the second projection, agree. -/
theorem overlapMap_eq (he : Compatible (canonicalDatum p A₀.toGrp) D (groupHom e.hom))
    (hcompat : PolarizedEtaleDescentCompatible P D W lam)
    (Wd : DualWitness ((baseChange (fst p ≫ p)).obj A₀))
    (Wc₁ : DualWitness ((baseChange (fst p)).obj ((baseChange p).obj A₀)))
    (Wc₂ : DualWitness ((baseChange (snd p)).obj ((baseChange p).obj A₀))) :
    DualWitness.transportMap P (baseChangeCompIso p (fst p) A₀) Wd Wc₁
        ((V.pullback P p).pullbackMap P (fst p) Wc₁ (upstairsMap (lam := lam) e V)) =
      DualWitness.transportMap P (baseChangeCompIso p (fst p) A₀ ≪≫ canonicalIso A₀) Wd Wc₂
        ((V.pullback P p).pullbackMap P (snd p) Wc₂ (upstairsMap (lam := lam) e V)) := by
  let W₁ := W.pullback P (fst p)
  let W₂ := W.pullback P (snd p)
  let eov := ofGrpIso (A := (baseChange (fst p)).obj A) (B := (baseChange (snd p)).obj A)
    D.overlap
  have hc : DualWitness.transportMap P eov W₁ W₂ (W.pullbackMap P (snd p) W₂ lam) =
      W.pullbackMap P (fst p) W₁ lam := hcompat
  have hiso : (baseChange (fst p)).mapIso e ≪≫ eov =
      canonicalIso A₀ ≪≫ (baseChange (snd p)).mapIso e :=
    Iso.ext (congrArg Additive.ofMul he)
  rw [upstairsMap, pullbackMap_transportMap P e (V.pullback P p) W (fst p) Wc₁ W₁ lam,
    pullbackMap_transportMap P e (V.pullback P p) W (snd p) Wc₂ W₂ lam, ← hc,
    transportMap_transportMap, transportMap_transportMap, transportMap_transportMap,
    Iso.trans_assoc, Iso.trans_assoc, hiso]

theorem isIso_hom {S : Scheme.{u}} {X Y : AbelianScheme S} (κ : X ≅ Y) : IsIso (hom κ.hom) :=
  ⟨⟨hom κ.inv, by rw [← hom_comp, Iso.hom_inv_id, hom_id],
    by rw [← hom_comp, Iso.inv_hom_id, hom_id]⟩⟩

theorem hom_kappa₁_fst (A₀ : AbelianScheme B) :
    hom (baseChangeCompIso p (fst p) A₀).hom ≫ pullback.fst (pullback.snd A₀.X.hom p) (fst p) ≫
      pullback.fst A₀.X.hom p = pullback.fst A₀.X.hom (fst p ≫ p) := by
  rw [← Category.assoc, ZariskiGluing.hom_baseChangeCompIso_fst]
  simp

theorem hom_kappa₁_snd (A₀ : AbelianScheme B) :
    hom (baseChangeCompIso p (fst p) A₀).hom ≫ pullback.snd (pullback.snd A₀.X.hom p) (fst p) =
      pullback.snd A₀.X.hom (fst p ≫ p) :=
  Over.w (groupHom (baseChangeCompIso p (fst p) A₀).hom).hom.hom

theorem hom_canonicalIso_fst (A₀ : AbelianScheme B) :
    hom (canonicalIso (p := p) A₀).hom ≫ pullback.fst (pullback.snd A₀.X.hom p) (snd p) ≫
      pullback.fst A₀.X.hom p =
        pullback.fst (pullback.snd A₀.X.hom p) (fst p) ≫ pullback.fst A₀.X.hom p :=
  canonicalOverlap_fst p A₀.toGrp

theorem hom_kappa₂_fst (A₀ : AbelianScheme B) :
    hom (baseChangeCompIso p (fst p) A₀ ≪≫ canonicalIso A₀).hom ≫
      pullback.fst (pullback.snd A₀.X.hom p) (snd p) ≫ pullback.fst A₀.X.hom p =
        pullback.fst A₀.X.hom (fst p ≫ p) := by
  rw [Iso.trans_hom, hom_comp, Category.assoc]
  exact (congrArg (hom (baseChangeCompIso p (fst p) A₀).hom ≫ ·)
    (hom_canonicalIso_fst A₀)).trans (hom_kappa₁_fst A₀)

theorem hom_kappa₂_snd (A₀ : AbelianScheme B) :
    hom (baseChangeCompIso p (fst p) A₀ ≪≫ canonicalIso A₀).hom ≫
      pullback.snd (pullback.snd A₀.X.hom p) (snd p) = pullback.snd A₀.X.hom (fst p ≫ p) :=
  Over.w (groupHom (baseChangeCompIso p (fst p) A₀ ≪≫ canonicalIso A₀).hom).hom.hom

theorem hom_kappa₂_fst_eq_map (A₀ : AbelianScheme B) :
    hom (baseChangeCompIso p (fst p) A₀ ≪≫ canonicalIso A₀).hom ≫
      pullback.fst (pullback.snd A₀.X.hom p) (snd p) =
        pullback.map A₀.X.hom (fst p ≫ p) A₀.X.hom p (𝟙 _) (snd p) (𝟙 _) (by simp)
          (by simp [pullback.condition]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, hom_kappa₂_fst]
    simp
  · rw [Category.assoc, pullback.condition (f := pullback.snd A₀.X.hom p) (g := snd p),
      ← Category.assoc, hom_kappa₂_snd]
    simp

/-- Homomorphisms into a base change of a base change are determined by their composite with
the projection to the original abelian scheme. -/
theorem hom_ext_of_fst_fst {T : Scheme.{u}} (r : T ⟶ U) {Y : AbelianScheme B}
    {Z : AbelianScheme T} {a b : Z ⟶ (baseChange r).obj ((baseChange p).obj Y)}
    (h : hom a ≫ pullback.fst (pullback.snd Y.X.hom p) r ≫ pullback.fst Y.X.hom p =
      hom b ≫ pullback.fst (pullback.snd Y.X.hom p) r ≫ pullback.fst Y.X.hom p) : a = b := by
  apply ZariskiGluing.hom_injective'
  have ws : hom a ≫ pullback.snd (pullback.snd Y.X.hom p) r =
      hom b ≫ pullback.snd (pullback.snd Y.X.hom p) r :=
    (Over.w (groupHom a).hom.hom).trans (Over.w (groupHom b).hom.hom).symm
  refine pullback.hom_ext (f := pullback.snd Y.X.hom p) (g := r) ?_ ws
  refine pullback.hom_ext (f := Y.X.hom) (g := p) ?_ ?_
  · simpa only [Category.assoc] using h
  · rw [Category.assoc, Category.assoc, pullback.condition (f := pullback.snd Y.X.hom p) (g := r),
      reassoc_of% ws]

theorem lhs_fst {A₀ D₀ : AbelianScheme B} (F : (baseChange p).obj A₀ ⟶ (baseChange p).obj D₀) :
    hom ((baseChange (fst p)).map F ≫ (canonicalIso D₀).hom) ≫
      pullback.fst (pullback.snd D₀.X.hom p) (snd p) ≫ pullback.fst D₀.X.hom p =
        pullback.fst (pullback.snd A₀.X.hom p) (fst p) ≫ hom F ≫ pullback.fst D₀.X.hom p := by
  rw [hom_comp, Category.assoc]
  refine (congrArg (hom ((baseChange (fst p)).map F) ≫ ·) (hom_canonicalIso_fst D₀)).trans ?_
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ pullback.fst D₀.X.hom p) (hom_baseChangeMap_fst (fst p) F))).trans
      (Category.assoc _ _ _)

theorem rhs_fst {A₀ D₀ : AbelianScheme B} (F : (baseChange p).obj A₀ ⟶ (baseChange p).obj D₀) :
    hom ((canonicalIso A₀).hom ≫ (baseChange (snd p)).map F) ≫
      pullback.fst (pullback.snd D₀.X.hom p) (snd p) ≫ pullback.fst D₀.X.hom p =
        hom (canonicalIso A₀).hom ≫ pullback.fst (pullback.snd A₀.X.hom p) (snd p) ≫ hom F ≫
          pullback.fst D₀.X.hom p := by
  rw [hom_comp, Category.assoc]
  refine congrArg (hom (canonicalIso A₀).hom ≫ ·) ?_
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ pullback.fst D₀.X.hom p) (hom_baseChangeMap_fst (snd p) F))).trans
      (Category.assoc _ _ _)

/-- A homomorphism between base changes along `p` is compatible with the canonical descent
data if a homomorphism over the overlap lies over it along both projections. -/
theorem compat_of_overlap {A₀ D₀ : AbelianScheme B}
    (F : (baseChange p).obj A₀ ⟶ (baseChange p).obj D₀)
    (G : (baseChange (fst p ≫ p)).obj A₀ ⟶ (baseChange (fst p ≫ p)).obj D₀)
    (h1 : hom G ≫ pullback.map D₀.X.hom (fst p ≫ p) D₀.X.hom p (𝟙 _) (fst p) (𝟙 _) (by simp)
        (by simp) =
      pullback.map A₀.X.hom (fst p ≫ p) A₀.X.hom p (𝟙 _) (fst p) (𝟙 _) (by simp) (by simp) ≫
        hom F)
    (h2 : hom G ≫ pullback.map D₀.X.hom (fst p ≫ p) D₀.X.hom p (𝟙 _) (snd p) (𝟙 _) (by simp)
        (by simp [pullback.condition]) =
      pullback.map A₀.X.hom (fst p ≫ p) A₀.X.hom p (𝟙 _) (snd p) (𝟙 _) (by simp)
        (by simp [pullback.condition]) ≫ hom F) :
    (baseChange (fst p)).map F ≫ (canonicalIso D₀).hom =
      (canonicalIso A₀).hom ≫ (baseChange (snd p)).map F := by
  apply hom_ext_of_fst_fst (snd p)
  rw [lhs_fst F, rhs_fst F]
  have := isIso_hom (baseChangeCompIso p (fst p) A₀)
  rw [← cancel_epi (hom (baseChangeCompIso p (fst p) A₀).hom)]
  have l := ZariskiGluing.hom_baseChangeCompIso_fst A₀ p (fst p)
  have r : hom (baseChangeCompIso p (fst p) A₀).hom ≫ hom (canonicalIso A₀).hom ≫
      pullback.fst (pullback.snd A₀.X.hom p) (snd p) =
        pullback.map A₀.X.hom (fst p ≫ p) A₀.X.hom p (𝟙 _) (snd p) (𝟙 _) (by simp)
          (by simp [pullback.condition]) := by
    rw [← Category.assoc, ← hom_comp, ← Iso.trans_hom]
    exact hom_kappa₂_fst_eq_map A₀
  calc hom (baseChangeCompIso p (fst p) A₀).hom ≫ pullback.fst (pullback.snd A₀.X.hom p) (fst p) ≫
        hom F ≫ pullback.fst D₀.X.hom p
      = (hom (baseChangeCompIso p (fst p) A₀).hom ≫
          pullback.fst (pullback.snd A₀.X.hom p) (fst p)) ≫ hom F ≫
            pullback.fst D₀.X.hom p := (Category.assoc _ _ _).symm
    _ = hom G ≫ pullback.map D₀.X.hom (fst p ≫ p) D₀.X.hom p (𝟙 _) (fst p) (𝟙 _) (by simp)
          (by simp) ≫ pullback.fst D₀.X.hom p := by
        rw [l, ← Category.assoc, ← h1, Category.assoc]
    _ = hom G ≫ pullback.map D₀.X.hom (fst p ≫ p) D₀.X.hom p (𝟙 _) (snd p) (𝟙 _) (by simp)
          (by simp [pullback.condition]) ≫ pullback.fst D₀.X.hom p := by
        simp
    _ = (hom (baseChangeCompIso p (fst p) A₀).hom ≫ hom (canonicalIso A₀).hom ≫
          pullback.fst (pullback.snd A₀.X.hom p) (snd p)) ≫ hom F ≫
            pullback.fst D₀.X.hom p := by
        rw [r]
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ pullback.fst D₀.X.hom p) h2).trans (Category.assoc _ _ _))
    _ = _ := by simp only [Category.assoc]

include e in
/-- The upstairs map, moved into the base change of the dual of `A₀`, is compatible with the
canonical descent data. -/
theorem upstairs_compatible
    (he : Compatible (canonicalDatum p A₀.toGrp) D (groupHom e.hom))
    (hcompat : PolarizedEtaleDescentCompatible P D W lam) :
    (baseChange (fst p)).map
        (upstairsMap (lam := lam) e V ≫ (V.baseChangeIso P p (V.pullback P p)).inv) ≫
        (canonicalIso (V.dual P)).hom =
      (canonicalIso A₀).hom ≫ (baseChange (snd p)).map
        (upstairsMap (lam := lam) e V ≫ (V.baseChangeIso P p (V.pullback P p)).inv) :=
  compat_of_overlap _ _
    (ZariskiGluing.polarization_overlap P V p (fst p) (fst p ≫ p) rfl (V.pullback P p)
      (V.pullback P (fst p ≫ p)) ((V.pullback P p).pullback P (fst p))
      (baseChangeCompIso p (fst p) A₀) (hom_kappa₁_fst A₀) (hom_kappa₁_snd A₀)
      (upstairsMap (lam := lam) e V)
      (DualWitness.transportMap P (baseChangeCompIso p (fst p) A₀) (V.pullback P (fst p ≫ p))
        ((V.pullback P p).pullback P (fst p))
        ((V.pullback P p).pullbackMap P (fst p) ((V.pullback P p).pullback P (fst p))
          (upstairsMap (lam := lam) e V))) rfl)
    (ZariskiGluing.polarization_overlap P V p (snd p) (fst p ≫ p) pullback.condition.symm
      (V.pullback P p) (V.pullback P (fst p ≫ p)) ((V.pullback P p).pullback P (snd p))
      (baseChangeCompIso p (fst p) A₀ ≪≫ canonicalIso A₀) (hom_kappa₂_fst A₀)
      (hom_kappa₂_snd A₀) (upstairsMap (lam := lam) e V)
      (DualWitness.transportMap P (baseChangeCompIso p (fst p) A₀) (V.pullback P (fst p ≫ p))
        ((V.pullback P p).pullback P (fst p))
        ((V.pullback P p).pullbackMap P (fst p) ((V.pullback P p).pullback P (fst p))
          (upstairsMap (lam := lam) e V)))
      (overlapMap_eq e V he hcompat (V.pullback P (fst p ≫ p))
        ((V.pullback P p).pullback P (fst p)) ((V.pullback P p).pullback P (snd p))))

/-- The compatibility of `upstairs_compatible`, as compatibility with the canonical descent
data of the underlying group schemes. -/
theorem compatible_of_eq {A₀ D₀ : AbelianScheme B}
    (F : (baseChange p).obj A₀ ⟶ (baseChange p).obj D₀)
    (h : (baseChange (fst p)).map F ≫ (canonicalIso D₀).hom =
      (canonicalIso A₀).hom ≫ (baseChange (snd p)).map F) :
    Compatible (canonicalDatum p A₀.toGrp) (canonicalDatum p D₀.toGrp) (groupHom F) :=
  congrArg groupHom h

variable [Etale p] [Surjective p]

/-- The descended polarization: the homomorphism `A₀ ⟶ V.dual P` whose base change along
`p` is the upstairs map moved into the base change of the dual of `A₀`. -/
def descendedMap (he : Compatible (canonicalDatum p A₀.toGrp) D (groupHom e.hom))
    (hcompat : PolarizedEtaleDescentCompatible P D W lam) : A₀ ⟶ V.dual P :=
  Additive.ofMul (EtaleHomDescent.hom p
    (groupHom (upstairsMap (lam := lam) e V ≫ (V.baseChangeIso P p (V.pullback P p)).inv))
    (compatible_of_eq _ (upstairs_compatible e V he hcompat)))

theorem baseChange_map_descendedMap
    (he : Compatible (canonicalDatum p A₀.toGrp) D (groupHom e.hom))
    (hcompat : PolarizedEtaleDescentCompatible P D W lam) :
    (baseChange p).map (descendedMap e V he hcompat) =
      upstairsMap (lam := lam) e V ≫ (V.baseChangeIso P p (V.pullback P p)).inv :=
  congrArg Additive.ofMul (EtaleHomDescent.baseChange_hom p _ _)

/-- The pullback of the descended map is the transport of the given polarization. -/
theorem pullbackMap_descendedMap
    (he : Compatible (canonicalDatum p A₀.toGrp) D (groupHom e.hom))
    (hcompat : PolarizedEtaleDescentCompatible P D W lam) :
    DualWitness.transportMap P e (V.pullback P p) W lam =
      V.pullbackMap P p (V.pullback P p) (descendedMap e V he hcompat) := by
  rw [DualWitness.pullbackMap, baseChange_map_descendedMap, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

/-- The descended map is a polarization. -/
theorem isPolarization_descendedMap (hlam : W.IsPolarization P lam)
    (he : Compatible (canonicalDatum p A₀.toGrp) D (groupHom e.hom))
    (hcompat : PolarizedEtaleDescentCompatible P D W lam) :
    V.IsPolarization P (descendedMap e V he hcompat) := by
  apply DualWitness.isPolarization_of_etale p P V
  rw [← pullbackMap_descendedMap]
  exact DualWitness.isPolarization_transportMap P e (V.pullback P p) W lam hlam

end Descent

end Langlands.AbelianScheme.PolarizedEtaleDescent
