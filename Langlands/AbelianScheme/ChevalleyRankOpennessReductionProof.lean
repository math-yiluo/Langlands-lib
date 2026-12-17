import Langlands.AbelianScheme.ChevalleyRankOpennessReduction
import Langlands.AlgebraicGeometry.NoetherianDvrSpecialization
import Langlands.Algebra.NagataOpennessCriterion
import Langlands.GroupScheme.SmoothConnectedSubalgebraDescentProof
import Langlands.GroupScheme.RelativeIdentityComponent.OpenSubgroup
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Openness of affine rank bounds from generic spreading and specialization -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme.ChevalleyRankOpenness

variable {S T : Scheme.{u}}

/-- Transport the inclusion of the neutral component while keeping its quotient. -/
theorem transport {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    {G H : CommGroupScheme (Spec (CommRingCat.of Ω))} [Smooth H.X.hom]
    (e : G.toGrp ≅ H.toGrp) {a t : ℕ} (h : HasChevalleyRanks G a t) :
    HasChevalleyRanks H a t := by
  obtain ⟨J, i, hi, hq⟩ := h
  have : IsIso e.hom.hom.hom.left :=
    (Over.forget _).map_isIso ((Grp.forget _).map e.hom)
  exact ⟨J, Additive.ofMul (CommGroupScheme.groupHom i ≫ e.hom),
    GroupScheme.RelativeIdentityComponent.comp_open e.hom _ hi, hq⟩

/-- Any one geometric point with known ranks tests membership in the locus. -/
theorem mem_iff (hw : ChevalleyRanksWellDefinedStatement.{u})
    (G : CommGroupScheme S) (hs : Smooth G.X.hom) (p : ℕ → ℕ → Prop)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)
    {x : S} (hx : x ∈ Set.range s) {a t : ℕ}
    (h : HasChevalleyRanks ((CommGroupScheme.baseChange s).obj G) a t) :
    x ∈ chevalleyRankLocus G p ↔ p a t := by
  refine ⟨?_, fun hp => ⟨Ω, inferInstance, inferInstance, s, a, t, hx, h, hp⟩⟩
  rintro ⟨K, hK, haK, r, a', t', hx', h', hp⟩
  have hsingle (F : Type u) [Field F] (b : Spec (CommRingCat.of F) ⟶ S)
      (hb : x ∈ Set.range b) : Set.range b = {x} := by
    obtain ⟨y, rfl⟩ := hb
    ext z
    exact ⟨fun ⟨w, hw⟩ => hw.symm.trans (congrArg b (Subsingleton.elim w y)),
      fun hz => ⟨y, Eq.symm hz⟩⟩
  obtain ⟨rfl, rfl⟩ := (hw S G hs).2.1 Ω s K r a t a' t'
    ((hsingle Ω s hx).trans (hsingle K r hx').symm) h h'
  exact hp

/-- The rank locus pulls back even when the model is given up to isomorphism. -/
theorem pullback_locus (hw : ChevalleyRanksWellDefinedStatement.{u})
    (b : T ⟶ S) (G : CommGroupScheme S) (hs : Smooth G.X.hom)
    (F : CommGroupScheme T) (hf : Smooth F.X.hom)
    (e : F.toGrp ≅ (GroupScheme.baseChange b).obj G.toGrp) (p : ℕ → ℕ → Prop) :
    chevalleyRankLocus F p = b ⁻¹' chevalleyRankLocus G p := by
  ext x
  let Ω := AlgebraicClosure (T.residueField x)
  let s : Spec (CommRingCat.of Ω) ⟶ T :=
    Spec.map (CommRingCat.ofHom (algebraMap (T.residueField x) Ω)) ≫ T.fromSpecResidueField x
  have hx : x ∈ Set.range s := ⟨IsLocalRing.closedPoint Ω, Scheme.fromSpecResidueField_apply x _⟩
  have hbx : b x ∈ Set.range (s ≫ b) := by
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, congrArg b hy⟩
  obtain ⟨a, t, h⟩ := (hw T F hf).1 Ω s
  have : Smooth ((CommGroupScheme.baseChange (s ≫ b)).obj G).X.hom :=
    inferInstanceAs (Smooth (pullback.snd G.X.hom (s ≫ b)))
  have h' : HasChevalleyRanks ((CommGroupScheme.baseChange (s ≫ b)).obj G) a t :=
    transport ((GroupScheme.baseChange s).mapIso e ≪≫
      (GroupScheme.baseChangeCompIso b s G.toGrp).symm) h
  exact (mem_iff hw F hf p s hx h).trans (mem_iff hw G hs p (s ≫ b) hbx h').symm

/-- Testing specializations with traits suffices on a locally Noetherian base. -/
theorem stable [IsLocallyNoetherian S] (hw : ChevalleyRanksWellDefinedStatement.{u})
    (hd : ChevalleyRankDvrSpecializationStatement.{u}) (G : CommGroupScheme S)
    (hs : Smooth G.X.hom) (hc : GeometricallyConnected G.X.hom) (n : ℕ) :
    StableUnderGeneralization (chevalleyRankLocus G fun _ t => t ≤ n) := by
  intro x y hyx hx
  by_cases h : y = x
  · exact h.symm ▸ hx
  obtain ⟨D⟩ := Langlands.AlgebraicGeometry.nonempty_dvrSpecialization S y x hyx h
  let F := (CommGroupScheme.baseChange D.map).obj G
  have hf : Smooth F.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom D.map))
  have hfc : GeometricallyConnected F.X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd G.X.hom D.map))
  have he := pullback_locus hw D.map G hs F hf (Iso.refl _) (fun _ t => t ≤ n)
  have hx' : IsLocalRing.closedPoint D.ring ∈ chevalleyRankLocus F (fun _ t => t ≤ n) := by
    rw [he, Set.mem_preimage, D.closed_image]
    exact hx
  have hy := hd D.ring F hf hfc n hx'
  rwa [he, Set.mem_preimage, D.generic_image] at hy

/-- Nagata's openness criterion applied to the integral closed subschemes
of a finite type affine scheme. -/
theorem open_of_generic (A : CommRingCat.{u}) [Algebra.FiniteType ℤ A]
    (U : Set (Spec A)) (hs : StableUnderGeneralization U)
    (hg : ∀ (R : CommRingCat.{u}) [IsDomain R] [Algebra.FiniteType ℤ R]
      (f : Spec R ⟶ Spec A), f (genericPoint (Spec R)) ∈ U →
      ∃ V : (Spec R).Opens, genericPoint (Spec R) ∈ V ∧ (V : Set (Spec R)) ⊆ f ⁻¹' U) :
    IsOpen U := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  refine Langlands.Algebra.isOpen_of_stableUnderGeneralization_of_forall_exists
    (A := A) hs fun p hp => ?_
  let R := CommRingCat.of (A ⧸ p.asIdeal)
  let q : A →+* R := Ideal.Quotient.mk p.asIdeal
  let f : Spec R ⟶ Spec A := Spec.map (CommRingCat.ofHom q)
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker q = p.asIdeal := Ideal.mk_ker
  have hgen : f (genericPoint (Spec R)) = p := by
    rw [genericPoint_eq_bot_of_affine]
    apply PrimeSpectrum.ext
    exact hker
  obtain ⟨V, hV, hVU⟩ := hg R f (hgen.symm ▸ hp)
  have hind : Topology.IsInducing f := PrimeSpectrum.comap_isInducing_of_surjective R q hq
  obtain ⟨W, hW, hWV⟩ := hind.isOpen_iff.mp V.isOpen
  have hpW : p ∈ W := by
    rw [← hgen, ← Set.mem_preimage, hWV]
    exact hV
  obtain ⟨_, ⟨r, rfl⟩, hpr, hr⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hW p hpW
  refine ⟨r, hpr, fun z hpz hrz => ?_⟩
  have hz : z ∈ Set.range f := by
    change z ∈ Set.range (PrimeSpectrum.comap q)
    rw [range_comap_of_surjective R q hq, hker]
    exact hpz
  obtain ⟨z', rfl⟩ := hz
  apply hVU (a := z')
  rw [← hWV]
  exact hr hrz

/-- Openness on affine bases of finite type over the integers. -/
theorem finiteType (hw : ChevalleyRanksWellDefinedStatement.{u})
    (hd : ChevalleyRankDvrSpecializationStatement.{u})
    (hg : ChevalleyRankGenericBoundStatement.{u})
    (A : CommRingCat.{u}) [Algebra.FiniteType ℤ A] (G : CommGroupScheme (Spec A))
    (hs : Smooth G.X.hom) (hc : GeometricallyConnected G.X.hom) (n : ℕ) :
    IsOpen (chevalleyRankLocus G fun _ t => t ≤ n) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  refine open_of_generic A _ (stable hw hd G hs hc n) ?_
  intro R _ _ f hx
  let H := (CommGroupScheme.baseChange f).obj G
  have hH : Smooth H.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom f))
  have hHc : GeometricallyConnected H.X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd G.X.hom f))
  have he := pullback_locus hw f G hs H hH (Iso.refl _) (fun _ t => t ≤ n)
  rw [← he]
  apply hg hw R H hH hHc n
  rw [he]
  exact hx

/-- A finitely generated model suffices for an arbitrary affine base. -/
theorem affine (hw : ChevalleyRanksWellDefinedStatement.{u})
    (hd : ChevalleyRankDvrSpecializationStatement.{u})
    (hg : ChevalleyRankGenericBoundStatement.{u})
    (A : CommRingCat.{u}) (G : CommGroupScheme (Spec A))
    (hs : Smooth G.X.hom) (hc : GeometricallyConnected G.X.hom) (n : ℕ) :
    IsOpen (chevalleyRankLocus G fun _ t => t ≤ n) := by
  obtain ⟨R, hR, H, hHs, hHc, ⟨e⟩⟩ :=
    CommGroupScheme.smoothConnectedSubalgebraDescent A G hs hc
  have : Algebra.FiniteType ℤ ↥R := (Subalgebra.fg_iff_finiteType _).mp hR
  let b := Spec.map (CommRingCat.ofHom (algebraMap ↥R A))
  rw [pullback_locus hw b H hHs G hs e]
  exact (finiteType hw hd hg (CommRingCat.of ↥R) H hHs hHc n).preimage b.continuous

end Langlands.AbelianScheme.ChevalleyRankOpenness

namespace Langlands.AbelianScheme

/-- Affine rank bounds are open under the generic and DVR hypotheses. -/
theorem chevalleyRankOpennessReduction : ChevalleyRankOpennessReductionStatement.{u} := by
  intro hw hd hg S G hs hc n
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) (by trivial)
  let b := hU.fromSpec
  let F := (CommGroupScheme.baseChange b).obj G
  have hf : Smooth F.X.hom := inferInstanceAs (Smooth (pullback.snd G.X.hom b))
  have hfc : GeometricallyConnected F.X.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd G.X.hom b))
  have ho := ChevalleyRankOpenness.affine hw hd hg Γ(S, U) F hf hfc n
  rw [ChevalleyRankOpenness.pullback_locus hw b G hs F hf (Iso.refl _)] at ho
  obtain ⟨y, hy⟩ : x ∈ Set.range b := by rw [hU.range_fromSpec]; exact hxU
  refine ⟨_, Set.image_preimage_subset b _, b.isOpenMap _ ho, y, ?_, hy⟩
  rwa [Set.mem_preimage, hy]

end Langlands.AbelianScheme
