import Langlands.Representation.RealReductive.VoganSplitPairInduction
import Mathlib.Algebra.Lie.Prod

/-! # Pullback of a split extension of pairs -/

noncomputable section
namespace Langlands.Archimedean.HarishChandraPair.SplitPairInduction
universe u v w
variable {K K' : Type u} [Group K] [TopologicalSpace K] [Group K'] [TopologicalSpace K']
  {L M N B : Type v} [LieRing L] [LieAlgebra ℂ L] [LieRing M] [LieAlgebra ℂ M]
  [LieRing N] [LieAlgebra ℂ N] [LieRing B] [LieAlgebra ℂ B]
  {P : HarishChandraPair K L} {Q : HarishChandraPair K M} {A : HarishChandraPair K' B}
  (D : SplitPairInduction P Q N) (i : A.RelativePairHom P)

/-- Lie algebra of the inverse image with the preimage coordinate retained. -/
def pullLie : LieSubalgebra ℂ (B × M) where
  carrier := {x | D.proj.lieHom x.2 = i.lieHom x.1}
  zero_mem' := (map_zero _).trans (map_zero _).symm
  add_mem' {x y} hx hy := (map_add D.proj.lieHom x.2 y.2).trans
    ((congrArg₂ (· + ·) hx hy).trans (map_add i.lieHom x.1 y.1).symm)
  smul_mem' c x hx := (map_smul D.proj.lieHom c x.2).trans
    ((congrArg (c • ·) hx).trans (map_smul i.lieHom c x.1).symm)
  lie_mem' {x y} hx hy := (LieHom.map_lie D.proj.lieHom x.2 y.2).trans
    ((congrArg₂ (⁅·,·⁆) hx hy).trans (LieHom.map_lie i.lieHom x.1 y.1).symm)

def pullSectionLie : B →ₗ⁅ℂ⁆ D.pullLie i where
  toFun x := ⟨(x,D.sect.lieHom (i.lieHom x)),D.split _⟩
  map_add' x y := Subtype.ext <| Prod.ext rfl (map_add (D.sect.lieHom.comp i.lieHom) x y)
  map_smul' c x := Subtype.ext <| Prod.ext rfl (map_smul (D.sect.lieHom.comp i.lieHom) c x)
  map_lie' {x y} := Subtype.ext <| Prod.ext rfl (LieHom.map_lie (D.sect.lieHom.comp i.lieHom) x y)

def pullIncl : N →ₗ⁅ℂ⁆ D.pullLie i where
  toFun z := ⟨(0,D.incl z),(D.kill z).trans (map_zero i.lieHom).symm⟩
  map_add' x y := Subtype.ext <| Prod.ext (zero_add _).symm (map_add D.incl x y)
  map_smul' c x := Subtype.ext <| Prod.ext (smul_zero c).symm (map_smul D.incl c x)
  map_lie' {x y} := Subtype.ext <| Prod.ext (lie_zero _).symm (LieHom.map_lie D.incl x y)

def pullAd : Representation ℂ K' (D.pullLie i) :=
  Representation.subrepresentation (A.ad.prod (Q.ad.comp i.groupHom)) (D.pullLie i).toSubmodule
    fun k x hx => by
      change D.proj.lieHom (Q.ad (i.groupHom k) x.2) = i.lieHom (A.ad k x.1)
      rw [D.proj.map_ad,D.projK,i.map_ad,show D.proj.lieHom x.2 = i.lieHom x.1 from hx]

omit [TopologicalSpace K'] in
theorem pullSection_ad (k : K') (x : B) :
    D.pullSectionLie i (A.ad k x) = D.pullAd i k (D.pullSectionLie i x) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change D.sect.lieHom (i.lieHom (A.ad k x)) = Q.ad (i.groupHom k) (D.sect.lieHom (i.lieHom x))
  rw [i.map_ad,D.sect.map_ad,D.sectK]

/-- The compact group, compact Lie algebra and tangent curves are taken from the
source pair via the section. -/
def pullPair : HarishChandraPair K' (D.pullLie i) where
  kAlgebra := A.kAlgebra.map (D.pullSectionLie i)
  realForm := {x | x.val.1 ∈ A.realForm ∧ x.val.2 ∈ Q.realForm}
  ad := D.pullAd i
  ad_lie k x y := Subtype.ext <| Prod.ext (A.ad_lie k x.val.1 y.val.1)
    (Q.ad_lie (i.groupHom k) x.val.2 y.val.2)
  ad_mem_kAlgebra k x hx := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨_, A.ad_mem_kAlgebra k y hy,D.pullSection_ad i k y⟩
  IsTangent γ x := ∃ y, A.IsTangent γ y ∧ D.pullSectionLie i y = x

def pullMap : (D.pullPair i).RelativePairHom Q where
  groupHom := i.groupHom
  lieHom := (LieHom.snd ℂ B M).comp (D.pullLie i).incl
  map_kAlgebra _ hx := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact D.sect.map_kAlgebra _ (i.map_kAlgebra y hy)
  map_ad _ _ := rfl

theorem pullMap_isGeometric (hi : i.IsGeometric) : (D.pullMap i).IsGeometric := by
  refine ⟨hi.1,?_⟩
  rintro γ _ ⟨y,hy,rfl⟩
  have h := D.sectGeom.2 _ _ (hi.2 γ y hy)
  simp only [D.sectK] at h
  exact h

def pullSection : A.RelativePairHom (D.pullPair i) where
  groupHom := MonoidHom.id _
  lieHom := D.pullSectionLie i
  map_kAlgebra x hx := ⟨x,hx,rfl⟩
  map_ad := D.pullSection_ad i

def pullProj : (D.pullPair i).RelativePairHom A where
  groupHom := MonoidHom.id _
  lieHom := (LieHom.fst ℂ B M).comp (D.pullLie i).incl
  map_kAlgebra _ hx := by obtain ⟨y,hy,rfl⟩ := hx; exact hy
  map_ad _ _ := rfl

/-- The pullback has the same left regular factor, restricted along the second projection. -/
def pull (hi : i.IsGeometric) (h₁ : ∀ γ x, A.IsTangent γ x → γ 0 = 1) :
    SplitPairInduction A (D.pullPair i) N where
  proj := D.pullProj i
  sect := D.pullSection i
  incl := D.pullIncl i
  projK _ := rfl
  sectK _ := rfl
  projGeom := by
    refine ⟨continuous_id,?_⟩
    rintro γ _ ⟨y,hy,rfl⟩
    exact hy
  sectGeom := ⟨continuous_id,fun _ _ h => ⟨_,h,rfl⟩⟩
  split _ := rfl
  kill _ := rfl
  exact x hx := by
    change x.val.1 = 0 at hx
    obtain ⟨z,hz⟩ := D.exact x.val.2 (by
      rw [show D.proj.lieHom x.val.2 = i.lieHom x.val.1 from x.prop,hx,map_zero])
    exact ⟨z,Subtype.ext (Prod.ext hx.symm hz)⟩
  one γ _ h := h₁ γ _ h.choose_spec.1
  factor := D.factor.restrictAlong (D.pullMap i) (D.pullMap_isGeometric i hi)
  coord := D.coord
  fixed k := D.fixed (i.groupHom k)
  trivial x := D.trivial (i.lieHom x)
  step := D.step

variable (hi : i.IsGeometric) (h₁ : ∀ γ x, A.IsTangent γ x → γ 0 = 1)

open scoped TensorProduct

/-- Free induction and restriction commute on their common tensor coordinates. -/
theorem free_restrict (T : ModuleRep.{u,v,w} P) :
    ((D.free T).restrictAlong (D.pullMap i) (D.pullMap_isGeometric i hi)).Intertwines
      ((D.pull i hi h₁).free (T.restrictAlong i hi)) LinearMap.id := by
  constructor
  · intro k a
    change (D.free T).groupAction (i.groupHom k) a =
      ((D.pull i hi h₁).free (T.restrictAlong i hi)).groupAction k a
    induction a using TensorProduct.inductionOn with
    | add _ _ h h' => erw [map_add,map_add,h,h']; rfl
    | tmul x y =>
      change T.groupAction (D.proj.groupHom (i.groupHom k)) x ⊗ₜ[ℂ] D.factor.groupAction (i.groupHom k) y =
        T.groupAction (i.groupHom k) x ⊗ₜ[ℂ] D.factor.groupAction (i.groupHom k) y
      rw [D.projK]
  · intro z a
    change (D.free T).lieAction z.val.2 a =
      ((D.pull i hi h₁).free (T.restrictAlong i hi)).lieAction z a
    induction a using TensorProduct.inductionOn with
    | add _ _ h h' => erw [map_add,map_add,h,h']; rfl
    | tmul x y =>
      change T.lieAction (D.proj.lieHom z.val.2) x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] D.factor.lieAction z.val.2 y =
        T.lieAction (i.lieHom z.val.1) x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] D.factor.lieAction z.val.2 y
      rw [show D.proj.lieHom z.val.2 = i.lieHom z.val.1 from z.prop]

set_option maxHeartbeats 900000 in
/-- A counit for coinduction along the pullback map is still a counit for
coinduction along the original map on restriction to the two sections. -/
theorem onSection_adjoint {W : ModuleRep.{u,v,max v w} (D.pullPair i)}
    {V : ModuleRep.{u,v,max v w} Q} {c : V.Space →ₗ[ℂ] W.Space}
    (h : ModuleRep.IsRightAdjointValue (D.pullMap i) W V c) :
    ModuleRep.IsRightAdjointValue i ((D.pull i hi h₁).onSection W) (D.onSection V) c := by
  let E := D.pull i hi h₁
  refine ⟨hi,?_,fun x => h.2.2.1 (E.sect.lieHom x),?_⟩
  · intro k x
    change c (V.groupAction (D.sect.groupHom (i.groupHom k)) x) = W.groupAction k (c x)
    rw [D.sectK]
    exact h.2.1 k x
  intro T f hf₁ hf₂
  let T' := T.restrictAlong i hi
  have hf : T'.Intertwines (E.onSection W) f := ⟨hf₁,hf₂⟩
  let t := E.extend (X := T') (H := W) f
  have ht : (E.free T').Intertwines W t := E.extend_intertwines hf
  have hR := D.free_restrict i hi h₁ T
  have ht' := ht.comp hR
  obtain ⟨g,⟨hg,hg'⟩,hu⟩ := h.2.2.2 (D.free T) t ht'.1 ht'.2
  have hg₀ : (D.onSection (D.free T)).Intertwines (D.onSection V) g :=
    ⟨fun k => hg.1 (D.sect.groupHom k),fun x => hg.2 (D.sect.lieHom x)⟩
  refine ⟨g.comp (D.unit T),⟨hg₀.comp (D.unit_intertwines T),?_⟩,?_⟩
  · rw [← LinearMap.comp_assoc,hg']
    exact LinearMap.ext (E.extend_unit (X := T') (H := W) f)
  rintro r ⟨hr,hr'⟩
  let s := D.extend (X := T) (H := V) r
  have hs : (D.free T).Intertwines V s := D.extend_intertwines hr
  have hcs : (E.free T').Intertwines W (c.comp s) := by
    constructor
    · intro k a
      change c (s ((E.free T').groupAction k a)) = W.groupAction k (c (s a))
      have e : (D.free T).groupAction (i.groupHom k) a = (E.free T').groupAction k a := hR.1 k a
      erw [← e,hs.1]; exact h.2.1 k (s a)
    · intro z a
      change c (s ((E.free T').lieAction z a)) = W.lieAction z (c (s a))
      have e : (D.free T).lieAction z.val.2 a = (E.free T').lieAction z a := hR.2 z a
      erw [← e,hs.2]; exact h.2.2.1 z (s a)
  have e : c.comp s = t := by
    refine E.free_ext hcs ht (fun x => ?_)
    change c (s (D.unit T x)) = t (E.unit T' x)
    rw [show s (D.unit T x) = r x from D.extend_unit (X := T) (H := V) r x,
      show t (E.unit T' x) = f x from E.extend_unit (X := T') (H := W) f x]
    exact LinearMap.congr_fun hr' x
  have eq := hu s ⟨hs,e⟩
  change s = g at eq
  rw [← eq]
  exact (LinearMap.ext (D.extend_unit (X := T) (H := V) r)).symm

end Langlands.Archimedean.HarishChandraPair.SplitPairInduction
