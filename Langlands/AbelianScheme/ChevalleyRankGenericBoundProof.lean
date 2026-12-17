import Langlands.AbelianScheme.ChevalleyRankGenericBound
import Langlands.AbelianScheme.ChevalleyRankConnectedFibre
import Langlands.GroupScheme.Descent.FiniteCoefficientHomGeneral
import Langlands.AlgebraicGeometry.AlgebraicSpace.StabilizerFibreLocalDimensionProof
import Langlands.AlgebraicGeometry.SmoothPureDimensionProof
import Langlands.AlgebraicGeometry.RelativeDimensionSublevelOpennessProof
import Langlands.AbelianScheme.SubalgebraDescentProof
import Langlands.AlgebraicGeometry.ConstructibleGenerizations

/-! # Spreading a bound on the generic affine rank -/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj
open CategoryTheory.Limits (pullback)
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.SchemeFiberGeometry

namespace Langlands.AbelianScheme

set_option maxHeartbeats 800000

namespace AffineRankGeneric

open GroupScheme
open Langlands.AlgebraicGeometry.AlgebraicSpace.StabilizerFibre (relativeTopologicalKrullDimAt_of_subsingleton)

variable {S T : Scheme.{u}}

/-- Relative local dimension of a group at the identity in each fibre. -/
noncomputable def unitDim (G : GroupScheme S) (x : S) : WithBot ℕ∞ :=
  relativeTopologicalKrullDimAt G.X.hom (η[G.X].left x)

theorem unitDim_baseChange (G : GroupScheme S) [LocallyOfFiniteType G.X.hom]
    (b : T ⟶ S) (x : T) : unitDim ((GroupScheme.baseChange b).obj G) x = unitDim G (b x) := by
  have he : η[((GroupScheme.baseChange b).obj G).X].left ≫ pullback.fst G.X.hom b =
      b ≫ η[G.X].left := by
    change (Functor.LaxMonoidal.ε (Over.pullback b) ≫
      (Over.pullback b).map η[G.X]).left ≫ _ = _
    simp only [Over.comp_left, Category.assoc, Over.pullback_map_left, pullback.lift_fst,
      Over.ε_pullback_left]
    rw [← Category.assoc]
    congr 1
    change inv (pullback.snd (𝟙 S) b) ≫ pullback.fst (𝟙 S) b = b
    apply (cancel_epi (pullback.snd (𝟙 S) b)).mp
    simp only [IsIso.hom_inv_id_assoc]
    simpa using (pullback.condition (f := 𝟙 S) (g := b))
  refine (relativeTopologicalKrullDimAt_baseChange (IsPullback.of_hasPullback G.X.hom b)
    (η[((GroupScheme.baseChange b).obj G).X].left x)).trans ?_
  exact congrArg (relativeTopologicalKrullDimAt G.X.hom) (congrArg (fun f : T ⟶ G.X.left => f x) he)

variable {k : Type u} [Field k]

theorem local_le {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (x : X) :
    SchemeFiberGeometry.topologicalKrullDimAt x ≤ SchemeFiberGeometry.topologicalKrullDimAt (i x) := by
  obtain ⟨V, hx, hV⟩ := exists_open_topologicalKrullDim_eq_at (i x)
  let U : TopologicalSpace.Opens X := ⟨i ⁻¹' V, V.isOpen.preimage i.continuous⟩
  refine (topologicalKrullDimAt_le_open x U hx).trans (le_trans ?_ hV.le)
  exact ((i.isClosedEmbedding.isEmbedding.homeomorphImage (U : Set X)).isHomeomorph.topologicalKrullDim_eq _).trans_le
    ((Topology.IsEmbedding.inclusion
      (show i '' (U : Set X) ⊆ V from fun _ ⟨_, hz, hzy⟩ => hzy ▸ hz)).isInducing.topologicalKrullDim_le)

/-- Every smooth connected affine closed subgroup maps into the kernel. -/
theorem le_kernel {G H : GroupScheme (Spec (CommRingCat.of k))}
    [Smooth H.X.hom] [IsAffineHom H.X.hom] [ConnectedSpace H.X.left]
    (j : H ⟶ G) [IsClosedImmersion j.hom.hom.left]
    {A : AbelianScheme (Spec (CommRingCat.of k))} (q : G ⟶ A.toGrp)
    {K : GroupScheme (Spec (CommRingCat.of k))} (e : K ≅ GroupScheme.kernel q)
    (x : Spec (CommRingCat.of k)) : unitDim H x ≤ unitDim K x := by
  have h : j.hom.hom ≫ q.hom.hom = 1 := by
    change (j ≫ q).hom.hom = 1
    rw [eq_one_of_smooth_connected_affine_of_proper (j ≫ q)]
    rfl
  let i := (kernelPointsEquiv q H.X).symm ⟨j.hom.hom, h⟩ ≫ e.inv.hom.hom
  let l := e.hom ≫ GroupScheme.kernelι q
  have hi : i ≫ l.hom.hom = j.hom.hom := by
    have h1 : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ :=
      (Grp.forget _).mapIso e |>.inv_hom_id
    change (_ ≫ e.inv.hom.hom) ≫ e.hom.hom.hom ≫ (GroupScheme.kernelι q).hom.hom = _
    rw [Category.assoc, ← Category.assoc e.inv.hom.hom, h1, Category.id_comp]
    exact congrArg Subtype.val ((kernelPointsEquiv q H.X).apply_symm_apply ⟨j.hom.hom, h⟩)
  have : IsClosedImmersion (i.left ≫ l.hom.hom.left) := by
    rw [← Over.comp_left, hi]
    infer_instance
  have : IsClosedImmersion l.hom.hom.left := AffineRankFibre.closed_comp
    (AffineRankFibre.closed_iso e) (kernelι_isClosedImmersion q)
  have : IsClosedImmersion i.left := IsClosedImmersion.of_comp_isClosedImmersion _ l.hom.hom.left
  have hu : η[H.X].left ≫ i.left = η[K.X].left := by
    apply (cancel_mono l.hom.hom.left).mp
    have hij : i.left ≫ l.hom.hom.left = j.hom.hom.left := congrArg (fun f => f.left) hi
    rw [Category.assoc, hij]
    exact (congrArg (fun f => f.left) (IsMonHom.one_hom j.hom.hom)).trans
      (congrArg (fun f => f.left) (IsMonHom.one_hom l.hom.hom)).symm
  unfold unitDim
  rw [relativeTopologicalKrullDimAt_of_subsingleton, relativeTopologicalKrullDimAt_of_subsingleton]
  exact (local_le i.left (η[H.X].left x)).trans_eq (by rw [← Scheme.Hom.comp_apply, hu])

theorem unitDim_smooth (G : GroupScheme (Spec (CommRingCat.of k))) {t : ℕ}
    (ht : SmoothOfRelativeDimension t G.X.hom) (x : Spec (CommRingCat.of k)) :
    unitDim G x = (t : WithBot ℕ∞) := by
  unfold unitDim
  rw [relativeTopologicalKrullDimAt_of_subsingleton]
  exact fieldSmooth_topologicalKrullDimAt k _ G.X.hom t _

/-- A bound on the kernel at a point of the model bounds the geometric affine rank
at its image. The descended homomorphism need not be a quotient here. -/
theorem image_mem (P : CommGroupScheme S) (hs : Smooth P.X.hom)
    (hc : GeometricallyConnected P.X.hom) (b : T ⟶ S)
    {G : GroupScheme T} (e : (GroupScheme.baseChange b).obj P.toGrp ≅ G)
    {A : AbelianScheme T} (q : G ⟶ A.toGrp)
    [LocallyOfFiniteType (GroupScheme.kernel q).X.hom]
    (x : T) {n : ℕ} (hx : unitDim (GroupScheme.kernel q) x ≤ (n : WithBot ℕ∞)) :
    b x ∈ chevalleyRankLocus P (fun _ t => t ≤ n) := by
  let L := AlgebraicClosure (T.residueField x)
  let s := Spec.algebraMap (T.residueField x) L ≫ T.fromSpecResidueField x
  let y : Spec (CommRingCat.of L) := IsLocalRing.closedPoint L
  have hy : s y = x := Scheme.fromSpecResidueField_apply x _
  obtain ⟨a, t, ht⟩ := exists_chevalleyRanks_baseChange P hs L (s ≫ b)
  refine ⟨L, inferInstance, inferInstance, s ≫ b, a, t, ⟨y, congrArg b hy⟩, ht, ?_⟩
  let J := (CommGroupScheme.baseChange (s ≫ b)).obj P
  have : GeometricallyConnected J.X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd P.X.hom (s ≫ b)))
  obtain ⟨⟨B, r, hr, -, hd⟩, -⟩ := GeometricChevalley.on_component (i := 𝟙 J)
    (GroupScheme.isRelativeIdentityComponent_id_of_geometricallyConnected J.toGrp)
    (inferInstanceAs (Smooth (pullback.snd P.X.hom (s ≫ b)))) ht
  let f := CommGroupScheme.groupHom r
  let H := GroupScheme.kernel f
  have : Smooth H.X.hom := hr.2.2.1
  have : IsAffineHom H.X.hom := hr.2.2.2.1
  have : ConnectedSpace H.X.left := hr.2.2.2.2
  let d := GroupScheme.baseChangeCompIso b s P.toGrp ≪≫ (GroupScheme.baseChange s).mapIso e
  let j := GroupScheme.kernelι f ≫ d.hom
  have : IsClosedImmersion j.hom.hom.left := AffineRankFibre.closed_comp
    (kernelι_isClosedImmersion f) (AffineRankFibre.closed_iso d)
  have htn : (t : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := by
    rw [← unitDim_smooth H hd y]
    refine (le_kernel j (A := (AbelianScheme.baseChange s).obj A)
      ((GroupScheme.baseChange s).map q) (kernelBaseChangeIso s q) y).trans ?_
    rw [unitDim_baseChange, hy]
    exact hx
  exact_mod_cast htn

open GroupScheme.Descent GroupScheme.Descent.FiniteCoefficient

variable (R : Type u) [CommRing R] [Algebra R k]

/-- Enlarge the ring of definition of an abelian variety to include the base coefficients. -/
theorem abelian_model (A : AbelianScheme (Spec (CommRingCat.of k))) :
    ∃ B : Subalgebra R k, B.FG ∧
      ∃ H : AbelianScheme (Spec (CommRingCat.of B)),
        Nonempty (A.toGrp ≅ (GroupScheme.baseChange (Spec.algebraMap B k)).obj H.toGrp) := by
  obtain ⟨U, hU, A₀, ⟨e⟩⟩ := subalgebraDescent (CommRingCat.of k) A
  obtain ⟨s, hs, he⟩ := Subalgebra.fg_def.mp hU
  let B := Algebra.adjoin R s
  have hUB : U ≤ B.restrictScalars ℤ := by
    rw [← he]
    exact Algebra.adjoin_le (show s ⊆ B from Algebra.subset_adjoin)
  let a : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of U) :=
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hUB).toRingHom)
  let b := Spec.algebraMap B k
  let c := Spec.algebraMap U k
  have h : b ≫ a = c := by
    dsimp [b, a, c, Spec.algebraMap]
    rw [← Spec.map_comp]
    rfl
  let d : A.toGrp ≅ (GroupScheme.baseChange c).obj A₀.toGrp :=
    { hom := groupHom e.hom
      inv := groupHom e.inv
      hom_inv_id := congrArg groupHom e.hom_inv_id
      inv_hom_id := congrArg groupHom e.inv_hom_id }
  exact ⟨B, Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩, (AbelianScheme.baseChange a).obj A₀,
    ⟨d ≪≫ (pullbackComparison a b c h A₀.toGrp).symm⟩⟩

theorem subalgebra_lfp [IsNoetherianRing R] (B : Subalgebra R k) (hB : B.FG) :
    LocallyOfFinitePresentation (Spec.algebraMap R B) := by
  rw [Spec.algebraMap, HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
  exact RingHom.FinitePresentation.of_finiteType.mp
    (RingHom.finiteType_algebraMap.mpr ((Subalgebra.fg_iff_finiteType B).mp hB))

/-- Descend a homomorphism and identify its geometric kernel on a finite type model. -/
theorem model [IsNoetherianRing R]
    (P : GroupScheme (Spec (CommRingCat.of R))) [QuasiCompact P.X.hom] [QuasiSeparated P.X.hom]
    {A : AbelianScheme (Spec (CommRingCat.of k))}
    (q : (GroupScheme.baseChange (Spec.algebraMap R k)).obj P ⟶ A.toGrp) {t : ℕ}
    (ht : SmoothOfRelativeDimension t (GroupScheme.kernel q).X.hom) :
    ∃ (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of R)) (y : Spec (CommRingCat.of k) ⟶ Y),
      y ≫ p = Spec.algebraMap R k ∧ LocallyOfFinitePresentation p ∧ QuasiCompact p ∧
      NoetherianSpace Y ∧ ∃ (G : GroupScheme Y) (_ : (GroupScheme.baseChange p).obj P ≅ G)
        (C : AbelianScheme Y) (g : G ⟶ C.toGrp),
        SmoothOfRelativeDimension t ((GroupScheme.baseChange y).obj (GroupScheme.kernel g)).X.hom := by
  obtain ⟨B, hB, H, ⟨d⟩⟩ := abelian_model R A
  let a := Spec.algebraMap R B
  let b := Spec.algebraMap B k
  let c := Spec.algebraMap R k
  have w : b ≫ a = c := by
    dsimp [a, b, c, Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  let G := (GroupScheme.baseChange a).obj P
  let e := pullbackComparison a b c w P
  let f : (GroupScheme.baseChange b).obj G ⟶ (GroupScheme.baseChange b).obj H.toGrp :=
    e.hom ≫ q ≫ d.hom
  have hf : SmoothOfRelativeDimension t (GroupScheme.kernel f).X.hom :=
    GeometricChevalley.dimension_iso (kernelSquareIso q f e.symm d (by
      exact e.inv_hom_id_assoc _)).symm ht
  have : QuasiCompact G.X.hom := inferInstanceAs (QuasiCompact (pullback.snd P.X.hom a))
  have : QuasiSeparated G.X.hom := inferInstanceAs (QuasiSeparated (pullback.snd P.X.hom a))
  obtain ⟨U, hU, -, g, hg⟩ := homGeneral B k G H.toGrp f ∅
  let j := Spec.algebraMap B U
  let y := Spec.algebraMap U k
  have v : y ≫ j = b := by
    dsimp [y, j, b, Spec.algebraMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  have : Algebra.FiniteType R B := (Subalgebra.fg_iff_finiteType B).mp hB
  have : Algebra.FiniteType B U := (Subalgebra.fg_iff_finiteType U).mp hU
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : IsNoetherianRing U := Algebra.FiniteType.isNoetherianRing B U
  have : LocallyOfFinitePresentation a := subalgebra_lfp R B hB
  have : LocallyOfFinitePresentation j := subalgebra_lfp B U hU
  refine ⟨Spec (CommRingCat.of U), j ≫ a, y, ?_, inferInstance, inferInstance, inferInstance,
    (GroupScheme.baseChange j).obj G, GroupScheme.baseChangeCompIso a j P,
    (AbelianScheme.baseChange j).obj H, g, ?_⟩
  · rw [← Category.assoc, v, w]
  · let i := kernelSquareIso ((GroupScheme.baseChange y).map g) f
      (pullbackComparison j y b v G) (pullbackComparison j y b v H.toGrp) hg.symm
    exact GeometricChevalley.dimension_iso (kernelBaseChangeIso y g ≪≫ i) hf

theorem neighbourhood {S Y : Scheme.{u}} [IrreducibleSpace S] [CompactSpace S]
    [QuasiSeparatedSpace S] [NoetherianSpace Y] (P : CommGroupScheme S) (hs : Smooth P.X.hom)
    (hc : GeometricallyConnected P.X.hom) (p : Y ⟶ S) [LocallyOfFinitePresentation p]
    [QuasiCompact p] {G : GroupScheme Y} (e : (GroupScheme.baseChange p).obj P.toGrp ≅ G)
    {C : AbelianScheme Y} (g : G ⟶ C.toGrp)
    (y : Spec (CommRingCat.of k) ⟶ Y) (x : Spec (CommRingCat.of k))
    (hx : p (y x) = genericPoint S) {t n : ℕ} (htn : t ≤ n)
    (ht : SmoothOfRelativeDimension t ((GroupScheme.baseChange y).obj (GroupScheme.kernel g)).X.hom) :
    ∃ U : S.Opens, genericPoint S ∈ U ∧ (U : Set S) ⊆ chevalleyRankLocus P (fun _ t => t ≤ n) := by
  let K := GroupScheme.kernel g
  have : LocallyOfFiniteType G.X.hom := by
    have : IsIso e.inv.hom.hom := (Grp.forget _).map_isIso e.inv
    have : IsIso e.inv.hom.hom.left := (Over.forget _).map_isIso e.inv.hom.hom
    have : LocallyOfFiniteType ((GroupScheme.baseChange p).obj P.toGrp).X.hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.snd P.X.hom p))
    rw [← Over.w e.inv.hom.hom]
    infer_instance
  have : LocallyOfFiniteType K.X.hom := by
    rw [← Over.w (GroupScheme.kernelι g).hom.hom]
    infer_instance
  let W : Set Y := {z | unitDim K z ≤ (n : WithBot ℕ∞)}
  have hW : IsOpen W := (relativeDimensionSublevelOpenness_proof K.X.hom n).preimage
    η[K.X].left.continuous
  have hI := p.isConstructible_image ((NoetherianSpace.isCompact W).isConstructible hW)
  have hη : genericPoint S ∈ p '' W := by
    refine ⟨y x, ?_, hx⟩
    change unitDim K (y x) ≤ (n : WithBot ℕ∞)
    rw [← unitDim_baseChange, unitDim_smooth _ ht]
    exact_mod_cast htn
  obtain ⟨U, hU, hηU, hUS⟩ := exists_open_constructible_membership_on_generic (genericPoint_spec S) hI
  refine ⟨⟨U, hU⟩, hηU, ?_⟩
  intro z hz
  obtain ⟨w, hw, rfl⟩ := (hUS z ⟨trivial, hz⟩).mpr hη
  exact image_mem P hs hc p e g w hw

end AffineRankGeneric

open AffineRankGeneric

theorem chevalleyRankGenericBound : ChevalleyRankGenericBoundStatement.{u} := by
  intro _ R _ _ P hs hc n hx
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have : QuasiCompact P.X.hom := AffineRankFibre.qc P.toGrp hs hc
  have : IsLocallyNoetherian P.X.left := LocallyOfFiniteType.isLocallyNoetherian P.X.hom
  obtain ⟨L, _, _, s, a, t, ⟨x, hx⟩, h, htn⟩ := hx
  let : Algebra R L := (Spec.preimage s).hom.toAlgebra
  have he : Spec.algebraMap R L = s := Spec.map_preimage s
  rw [← he] at h hx
  obtain ⟨A, q, ht, -⟩ := AffineRankFibre.quotient_at P hs hc (Spec.algebraMap R L) h
  obtain ⟨Y, p, y, hy, _, _, _, G, e, C, g, hg⟩ := model R P.toGrp (A := A) q ht
  exact neighbourhood P hs hc p e g y x ((congrArg (fun f => f x) hy).trans hx) htn hg

end Langlands.AbelianScheme
