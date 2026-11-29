import Langlands.AbelianScheme.PolarizedAbelianSchemeEtaleDescentStatement
import Langlands.AbelianScheme.PolarizedFiniteLevel.DisjointAssembly
import Langlands.AbelianScheme.PolarizedFiniteLevel.PrimitivePolarizationTransport
import Langlands.GroupScheme.Descent.CoproductTestDatum

/-! # Coherence and connected tests for polarization preservation -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

open GroupScheme.Descent Langlands.AlgebraicGeometry

variable (P : Prerequisites.{u}) {S T V : Scheme.{u}}

/-- Transport through a composite is successive transport of the dual-valued map. -/
theorem DualWitness.transportMap_trans {A B C : AbelianScheme S} (e : A ≅ B) (f : B ≅ C)
    (W : DualWitness A) (X : DualWitness B) (Y : DualWitness C) (m : C ⟶ Y.dual P) :
    DualWitness.transportMap P (e ≪≫ f) W Y m =
      DualWitness.transportMap P e W X (DualWitness.transportMap P f X Y m) := by
  simp only [DualWitness.transportMap, Iso.trans_hom, Category.assoc, W.map_comp P X Y]

/-- Transport of a dual-valued map commutes with actual base change. -/
theorem DualWitness.pullbackMap_transportMap {A B : AbelianScheme S} (e : A ≅ B)
    (W : DualWitness A) (X : DualWitness B) (b : T ⟶ S)
    (W' : DualWitness ((baseChange b).obj A)) (X' : DualWitness ((baseChange b).obj B))
    (m : B ⟶ X.dual P) :
    W.pullbackMap P b W' (DualWitness.transportMap P e W X m) =
      DualWitness.transportMap P ((baseChange b).mapIso e) W' X' (X.pullbackMap P b X' m) := by
  simp only [DualWitness.pullbackMap, DualWitness.transportMap, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rw [W.baseChangeIso_naturality P X b W' X']

/-- Pullback in two chosen presentations of the dual differs by the transport
along the identity of the changed abelian scheme. -/
theorem DualWitness.pullbackMap_transport_refl {A : AbelianScheme S} (W : DualWitness A)
    (b : T ⟶ S) (X Y : DualWitness ((baseChange b).obj A)) (m : A ⟶ W.dual P) :
    DualWitness.transportMap P (Iso.refl _) X Y (W.pullbackMap P b Y m) =
      W.pullbackMap P b X m := by
  have h := W.baseChangeIso_naturality P W b X Y (𝟙 A)
  simp only [DualWitness.map_id, (baseChange b).map_id, Category.id_comp] at h
  simp only [DualWitness.transportMap, DualWitness.pullbackMap, Iso.refl_hom,
    Category.id_comp, Category.assoc, ← h]

/-- The actual abelian-scheme comparison for a map factoring through a chart. -/
def chartAbelianIso {A : AbelianScheme S} {B : AbelianScheme T}
    {b : T ⟶ S} {a : V ⟶ T} {r : V ⟶ S} (hr : a ≫ b = r)
    (e : (baseChange b).obj A ≅ B) : (baseChange r).obj A ≅ (baseChange a).obj B :=
  ofGrpIso (chartPullbackIso hr (grpIso e))

/-- A polarization comparison on a chart remains a comparison for every map
factoring through that chart. -/
theorem DualWitness.pullbackMap_chart {A : AbelianScheme S} {B : AbelianScheme T}
    (W : DualWitness A) (X : DualWitness B) (b : T ⟶ S) (e : (baseChange b).obj A ≅ B)
    (m : A ⟶ W.dual P) (n : B ⟶ X.dual P)
    (he : W.pullbackMap P b (W.pullback P b) m =
      DualWitness.transportMap P e (W.pullback P b) X n)
    (a : V ⟶ T) (r : V ⟶ S) (hr : a ≫ b = r) :
    W.pullbackMap P r (W.pullback P r) m =
      DualWitness.transportMap P (chartAbelianIso hr e)
        (W.pullback P r) (X.pullback P a) (X.pullbackMap P a (X.pullback P a) n) := by
  subst r
  let Wb := W.pullback P b
  let Wd := W.pullback P (a ≫ b)
  let Wa := Wb.pullback P a
  let Xa := X.pullback P a
  let c := baseChangeCompIso b a A
  have ec : chartAbelianIso rfl e = c ≪≫ (baseChange a).mapIso e := by
    have hg : chartPullbackIso rfl (grpIso e) =
        GroupScheme.baseChangeCompIso b a A.toGrp ≪≫ (GroupScheme.baseChange a).mapIso (grpIso e) := by
      simp [chartPullbackIso, GroupScheme.Descent.pullbackComparison]
    exact congrArg (ofGrpIso (A := (baseChange (a ≫ b)).obj A) (B := (baseChange a).obj B)) hg
  rw [W.pullbackMap_comp P b a Wb Wd Wa m]
  change DualWitness.transportMap P c Wd Wa (Wb.pullbackMap P a Wa (W.pullbackMap P b Wb m)) = _
  rw [ec, DualWitness.transportMap_trans P c _ Wd Wa Xa, he,
    DualWitness.pullbackMap_transportMap P e Wb X a Wa Xa]

/-- Preservation of actual polarizations can be checked on each member of a
disjoint open cover of the comparison base, using direct pullbacks. -/
theorem DualWitness.transportMap_eq_of_disjointCover {A : AbelianScheme S} (W : DualWitness A)
    (f g : T ⟶ S) (e : (GroupScheme.baseChange f).obj A.toGrp ≅ (GroupScheme.baseChange g).obj A.toGrp)
    (m : A ⟶ W.dual P) (𝒰 : T.OpenCover.{u}) [IsIso (Sigma.desc 𝒰.f)]
    (he : ∀ i, DualWitness.transportMap P (ofGrpIso (pullIso (𝒰.f i) rfl rfl e))
      (W.pullback P (𝒰.f i ≫ f)) (W.pullback P (𝒰.f i ≫ g))
      (W.pullbackMap P (𝒰.f i ≫ g) (W.pullback P (𝒰.f i ≫ g)) m) =
        W.pullbackMap P (𝒰.f i ≫ f) (W.pullback P (𝒰.f i ≫ f)) m) :
    DualWitness.transportMap P (ofGrpIso e) (W.pullback P f) (W.pullback P g)
      (W.pullbackMap P g (W.pullback P g) m) = W.pullbackMap P f (W.pullback P f) m := by
  apply DisjointAssembly.hom_ext 𝒰
  intro i
  let a := 𝒰.f i
  let Wf := W.pullback P f
  let Wg := W.pullback P g
  let Waf := Wf.pullback P a
  let Wag := Wg.pullback P a
  let Wd := W.pullback P (a ≫ f)
  let Wd' := W.pullback P (a ≫ g)
  let c := baseChangeCompIso f a A
  let d := baseChangeCompIso g a A
  let ef : (baseChange f).obj A ≅ (baseChange g).obj A := ofGrpIso e
  let ea : (baseChange (a ≫ f)).obj A ≅ (baseChange (a ≫ g)).obj A := ofGrpIso (pullIso a rfl rfl e)
  let l := W.pullbackMap P f Wf m
  let n := W.pullbackMap P g Wg m
  have ec : ea ≪≫ d = c ≪≫ (baseChange a).mapIso ef := by
    have hg : pullIso a rfl rfl e ≪≫ GroupScheme.baseChangeCompIso g a A.toGrp =
        GroupScheme.baseChangeCompIso f a A.toGrp ≪≫ (GroupScheme.baseChange a).mapIso e := by
      simp [pullIso, GroupScheme.Descent.pullbackComparison, Iso.trans_assoc]
    exact congrArg (ofGrpIso (A := (baseChange (a ≫ f)).obj A)
      (B := (baseChange a).obj ((baseChange g).obj A))) hg
  apply (cancel_mono (Wf.baseChangeIso P a Waf).hom).mp
  change Wf.pullbackMap P a Waf (DualWitness.transportMap P ef Wf Wg n) =
    Wf.pullbackMap P a Waf l
  apply (DualWitness.transportAddEquiv P c Wd Waf).injective
  change DualWitness.transportMap P c Wd Waf (Wf.pullbackMap P a Waf (DualWitness.transportMap P ef Wf Wg n)) =
    DualWitness.transportMap P c Wd Waf (Wf.pullbackMap P a Waf l)
  rw [DualWitness.pullbackMap_transportMap P ef Wf Wg a Waf Wag,
    ← DualWitness.transportMap_trans P c _ Wd Waf Wag, ← ec,
    DualWitness.transportMap_trans P ea d Wd Wd' Wag]
  have hl : W.pullbackMap P (a ≫ f) Wd m =
      DualWitness.transportMap P c Wd Waf (Wf.pullbackMap P a Waf l) :=
    W.pullbackMap_comp P f a Wf Wd Waf m
  have hn : W.pullbackMap P (a ≫ g) Wd' m =
      DualWitness.transportMap P d Wd' Wag (Wg.pullbackMap P a Wag n) :=
    W.pullbackMap_comp P g a Wg Wd' Wag m
  rw [← hn, ← hl]
  exact he i

/-- For a locally Noetherian étale cover, the actual polarization-preservation
equation follows from the equation on all connected tests of the double overlap. -/
theorem polarizedEtaleDescentCompatible_of_connectedTests {B U : Scheme.{u}}
    {p : U ⟶ B} [Etale p] [IsLocallyNoetherian U] {A : AbelianScheme U}
    (D : GroupScheme.Descent.Datum p A.toGrp) (W : DualWitness A) (m : A ⟶ W.dual P)
    (he : ∀ (Z : Scheme.{u}) [IsLocallyNoetherian Z] [ConnectedSpace Z] (a : Z ⟶ Overlap p),
      DualWitness.transportMap P (ofGrpIso (pullIso a rfl rfl D.overlap))
        (W.pullback P (a ≫ fst p)) (W.pullback P (a ≫ snd p))
        (W.pullbackMap P (a ≫ snd p) (W.pullback P (a ≫ snd p)) m) =
          W.pullbackMap P (a ≫ fst p) (W.pullback P (a ≫ fst p)) m) :
    PolarizedEtaleDescentCompatible P D W m := by
  let 𝒰 := componentOpenCover (Overlap p)
  have : IsIso (Sigma.desc 𝒰.f) := by
    change IsIso (Sigma.desc (componentι (Overlap p)))
    infer_instance
  exact W.transportMap_eq_of_disjointCover P (fst p) (snd p) D.overlap m 𝒰
    fun i => he _ (componentι (Overlap p) i)

end Langlands.AbelianScheme.PolarizedFiniteLevel
